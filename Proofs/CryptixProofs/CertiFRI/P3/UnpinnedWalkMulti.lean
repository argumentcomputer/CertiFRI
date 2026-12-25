import CryptixProofs.CertiFRI.P3.UnpinnedWalkFamily
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedSound
import CryptixProofs.CertiFRI.P3.PinnedWalkMultiFri
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# The variable-arity batch verifier without stage-1 pinning under the two challengers

`Stark.verifyBatchTensorMultiArity` is `Stark.verifyBatchTensor` with the opening proof of every
shard folded with variable arity (`Fri.verifyClaimsFromTensorMultiArity`). Its transcript is that
of the binary batch verifier (`P3/UnpinnedWalkGrammar.lean`) with the opening rounds of the
variable-arity pinned verifier (`P3/PinnedWalkMultiGrammar.lean`): `R = roundsM params shape`
folding rounds, `R` the length of the canonical arity schedule of the opening shape, then the
final message `finalMessageMulti`.

| round | message | samples |
|---|---|---|
| `0` to `4` | as for the binary verifier | as for the binary verifier |
| `5 + r`, `r < R` | `[digest commit_r]`, then the witness if `commitPowBits ≠ 0` | a word if `commitPowBits ≠ 0`, the folding challenge |
| `5 + R` | `finalMessageMulti arities finalPoly`, then the witness if `queryPowBits ≠ 0` | a word if `queryPowBits ≠ 0`, `numQueries` words |

## Main results

* `multiTail`: these opening rounds as a `FriTail`; `unpinnedGrammarM P key sys`, the grammar
  `unpinnedGrammarWith multiTail P key sys`.
* `roundOKUM_chain`: the grammar parses every round of the chain of a shard (`shardChainUM`).
* `shardUM_joint`, `unpinnedM_walk`: the variable-arity batch verifier that accepts with the
  log-strict challenger of a log whose rounds carry the challenges of `f` accepts with the ideal
  challenger of `f`, on every batch that passes the profile's preamble checks.
* `unpinnedGrammarFamM_walk`: the same walk for every member `sys.withFixedCommit d` of a family
  of fixed-trace commitments, from the coupling facts of the family grammar.
* `batchTranscriptSimulationM`, `batchTranscriptSimulationSqM`: the transcript simulator of the
  byte-level batch check `Profile.batchCheckOf` of a variable-arity profile
  (`P.multiArity = true`), with at most `S + 11` coordinate queries, at most `5` of them
  coordinates of squeeze queries, per byte-level query.
-/

namespace Cryptix.CertiFRI.P3.UnpinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Fri Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling
open ByteTranscript PinnedWalk PinnedWalkMulti PinnedWalkFamily

/-! ## The grammar -/

section Grammar

/-- The rounds of the variable-arity opening proof: those of the variable-arity pinned grammar
after its claimed values. -/
def multiTail : FriTail where
  sched params shape j := schedAtM params shape (j + 6)
  kinds params shape j ks := KindsAtM params shape (j + 6) ks
  unique _ _ _ _ _ h h' hw := kindsAtM_unique h h' hw
  ne_nil _ _ j := kindsAtM_nil (j + 6)

/-- **The grammar of the variable-arity batch verifier without stage-1 pinning.** -/
noncomputable abbrev unpinnedGrammarM (P : Profile) (key : Wire.Key)
    (sys : System Goldilocks Digest) : Grammar :=
  unpinnedGrammarWith multiTail P key sys

end Grammar

/-! ## The chain of a shard -/

section Chain

/-- **The chain of shard `k`** of the variable-arity batch verifier. -/
def shardChainUM (m0 : RawMsg) (β γ : GoldilocksExt3) (k : ℕ) {IP CP : Type}
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) (params : FriParams) :
    ℕ → RawMsg
  | 0 => m0
  | 1 => [.ext β]
  | 2 => .ext γ :: observeNat k :: secondMessage proof
  | 3 => [.digest proof.quotientCommit]
  | 4 => (claimValues claims).toList.map .ext
  | j + 5 =>
    if j < roundsM params (claimShape claims) then
      .digest (proof.openingProof.commitPhaseCommits.getD j default) ::
        (if params.commitPowBits = 0 then [] else
          [.base (proof.openingProof.commitPowWitnesses.getD j 0)])
    else finalMessageMulti (scheduleOfShape params (claimShape claims))
        proof.openingProof.finalPoly ++
      (if params.queryPowBits = 0 then [] else [.base proof.openingProof.queryPowWitness])

variable {P : Profile} {sys : System Goldilocks Digest}
  (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
  (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
include hN hNp

variable (key : Wire.Key)

theorem roundOKUM_chain {pre : BatchPreamble Goldilocks Digest}
    (hpre : PreOk sys P.bounds.toBounds pre)
    {β γ : GoldilocksExt3} {k : ℕ} (hk : k ≤ Admissible.boundsMax sys P.bounds) {IP CP : Type}
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    {claims : Array (CommitmentOpening GoldilocksExt3 Digest)}
    {hdr : ShardHeader Goldilocks Digest} (hh : pre.headers[k]? = some hdr)
    (hshape : claimShape claims = starkShape sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) hdr.active hdr.logDegrees)
    (hvne : (claimValues claims).toList ≠ []) (hfne : proof.openingProof.finalPoly.size ≠ 0) (i : ℕ)
    (hi : i ≤ roundsM sys.fri (claimShape claims) + 5) :
    RoundOK (unpinnedGrammarM P key sys)
      (shardChainUM (batchFirstMessage sys pre) β γ k proof claims sys.fri) i := by
  set ms := shardChainUM (batchFirstMessage sys pre) β γ k proof claims sys.fri with hms
  have hval : ValidU multiTail P sys (histOf ms i) (ms i) := by
    unfold ValidU
    rw [length_histOf]
    rcases i with _ | i
    · simp only [↓reduceIte]
      exact ⟨pre, hpre, rfl⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rcases i with _ | _ | _ | _ | j
    · rfl
    · exact ⟨proof.intermediateAccumulators.size, kinds_secondMessage_cons γ k proof⟩
    · rfl
    · exact ⟨fun h => hvne (List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp h)), kinds_map_ext _⟩
    · rw [histShapeU_chain hN hNp hpre rfl (by omega) rfl hh (by omega), ← hshape]
      show KindsAtM sys.fri (claimShape claims) (j + 6) ((ms (j + 5)).map obs3Kind)
      simp only [KindsAtM, ms, shardChainUM]
      by_cases hj : j < roundsM sys.fri (claimShape claims)
      · simp only [hj, ↓reduceIte, List.map_cons]
        split <;> rfl
      · have hj' : j = roundsM sys.fri (claimShape claims) := by omega
        simp only [hj, ↓reduceIte]
        refine ⟨hj', ?_, proof.openingProof.finalPoly.size, ?_⟩
        · intro h
          have hl := congrArg List.length h
          simp only [List.map_append, List.length_append, List.length_map, finalMessageMulti,
            Array.length_toList, List.length_nil] at hl
          omega
        rw [List.map_append, finalMessageMulti_kinds]
        split <;> rfl
  refine ⟨unpinnedGrammarWith_parse key hN hNp hval, ?_⟩
  rw [length_digestsIn, unpinnedGrammarWith_maxDigests]
  unfold ValidU at hval
  rw [length_histOf] at hval
  have hc1 : ∀ n, (List.replicate n (1 : Fin 3)).count 2 = 0 := fun n =>
    List.count_eq_zero.mpr fun h => by simp [List.mem_replicate] at h
  have hc0 : ∀ n, (List.replicate n (0 : Fin 3)).count 2 = 0 := fun n =>
    List.count_eq_zero.mpr fun h => by simp [List.mem_replicate] at h
  rcases i with _ | _ | _ | _ | _ | j
  · rw [← length_digestsIn]
    exact (digestsIn_batchFirstMessage_le sys P.bounds.toBounds hpre.shards).trans le_rfl
  all_goals simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hval
  · rw [hval]; simp
  · obtain ⟨n, hn⟩ := hval
    rw [hn]; simp [hc1]
  · rw [hval]; simp
  · rw [hval.2, hc1]; omega
  · rw [histShapeU_chain hN hNp hpre rfl (by omega) rfl hh (by omega), ← hshape] at hval
    change KindsAtM sys.fri (claimShape claims) (j + 6) _ at hval
    simp only [KindsAtM] at hval
    by_cases hj : j < roundsM sys.fri (claimShape claims)
    · simp only [hj, ↓reduceIte] at hval
      rw [hval]; split <;> simp
    · simp only [hj, ↓reduceIte] at hval
      obtain ⟨-, -, a, ha⟩ := hval
      rw [ha]; split <;> simp [hc1, hc0]

end Chain

/-! ## A shard -/

section Shard

variable {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest} {l : Log ByteAns}
  {fslots slots : ℕ} {s₀ : Digest} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}

/-- `finalPoly_ne_of_shardOkTensorMultiArity`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem finalPoly_ne_of_shardOkTensorMultiArityWith {qlog : Stark.Circuit Goldilocks → ℕ} {σ : Type} {iM : Mmcs Goldilocks Digest}
    {fM : Mmcs GoldilocksExt3 Digest} {C : Challenger σ Goldilocks GoldilocksExt3 Digest}
    {sys : System Goldilocks Digest} {s : σ} {β γ : GoldilocksExt3} {k : ℕ}
    {hdr : ShardHeader Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof}
    (h : shardOkTensorMultiArityWith qlog iM fM C sys s β γ k hdr proof = true) :
    proof.openingProof.finalPoly.size ≠ 0 := by
  unfold shardOkTensorMultiArityWith checkAfterChallengesTensorMultiArity at h
  simp only [Bool.and_eq_true, verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule] at h
  exact finalPoly_ne_of_shapeOkMultiArity h.2.2.1.2.2.1

theorem finalPoly_ne_of_shardOkTensorMultiArity {σ : Type} {iM : Mmcs Goldilocks Digest}
    {fM : Mmcs GoldilocksExt3 Digest} {C : Challenger σ Goldilocks GoldilocksExt3 Digest}
    {sys : System Goldilocks Digest} {s : σ} {β γ : GoldilocksExt3} {k : ℕ}
    {hdr : ShardHeader Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof}
    (h : shardOkTensorMultiArity iM fM C sys s β γ k hdr proof = true) :
    proof.openingProof.finalPoly.size ≠ 0 :=
  finalPoly_ne_of_shardOkTensorMultiArityWith (qlog := Stark.quotientLog) (h := h)

/-- `shardUM_joint`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem shardUM_jointWith {qlog : Stark.Circuit Goldilocks → ℕ} (hc : CouplingFacts .v6Batch l (unpinnedGrammarM P key sys) s₀ f)
    (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    {pre : BatchPreamble Goldilocks Digest} (hpre : PreOk sys P.bounds.toBounds pre)
    {β γ : GoldilocksExt3} {k : ℕ}
    (hk : k ≤ Admissible.boundsMax sys P.bounds) {hdr : ShardHeader Goldilocks Digest}
    (hh : pre.headers[k]? = some hdr) (H₁ : MerkleHasher Goldilocks Digest)
    (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest (prunedMmcs H₁).MultiProof
      (prunedMmcs H₂).MultiProof)
    {ms0 : ℕ → RawMsg} (h0 : ms0 0 = batchFirstMessage sys pre) (h1 : ms0 1 = [.ext β])
    {s : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (hA : RA .v6Batch l (unpinnedGrammarM P key sys) ms0 2 [.ext γ] s t)
    (h : shardOkTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l) sys
      (some s) β γ k hdr proof = true) :
    shardOkTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂) (idealChal s₀ f) sys t β γ k hdr
      proof = true := by
  have hNA := noneAbsorbing_strictLog .v6Batch l
  have hf0 : 0 < fslots := by omega
  have hs0 : 0 < slots := by omega
  have hfne := (finalPoly_ne_of_shardOkTensorMultiArityWith (qlog := qlog)) h
  unfold shardOkTensorMultiArityWith at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨hshape, hact⟩, hs1⟩, hlog⟩, hacc, hcheck⟩ := h
  refine ⟨⟨⟨⟨hshape, hact⟩, hs1⟩, hlog⟩, hacc, ?_⟩
  have hact' : hdr.active = proof.active := beq_iff_eq.mp hact
  have hlog' : hdr.logDegrees = proof.logDegrees := beq_iff_eq.mp hlog
  set acc := (claimsAccumulator β γ hdr.claims).2
  have hobs : (strictLog .v6Batch l).observe (some s) (observeNat k) =
      some (s.observe3 (observeNat k)) := rfl
  rw [hobs] at hcheck
  set s3 := s.observe3 (observeNat k)
  cases hst : (mainChallenges (strictLog .v6Batch l) (some s3) proof).state with
  | none =>
    rw [hNA.checkAfterChallengesTensorMultiArity_of_none _ _ sys proof _ β γ acc hst] at hcheck
    exact absurd hcheck Bool.false_ne_true
  | some sζ =>
  set ζ := (mainChallenges (strictLog .v6Batch l) (some s3) proof).zeta with hζ
  set claims := openingClaims sys proof ζ with hclaims
  set ms := shardChainUM (batchFirstMessage sys pre) β γ k proof claims sys.fri with hms
  have hshapeC : claimShape claims = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) hdr.active hdr.logDegrees := by
    rw [hclaims, claimShape_openingClaimsWith sys proof hshape ζ, hact', hlog']
  have hok := roundOKUM_chain hN hNp key hpre (β := β) (γ := γ) hk proof hh hshapeC
    ((claimValues_openingClaims_ne_nil'With (qlog := qlog)) sys proof hshape ζ) hfne
  have hsch := schedU_chain (T := multiTail) hN hNp key hpre (ms := ms) rfl hk rfl hh hshapeC
  have hA' : RA .v6Batch l (unpinnedGrammarM P key sys) ms 2 [.ext γ] s t := by
    refine hA.congr fun j hj => ?_
    rcases j with _ | _ | j
    · exact h0
    · exact h1
    · omega
  have hA3 := hA'.observe s₀ f (observeNat k)
  obtain ⟨hα, hζ', hS4⟩ := mainChallenges_joint s₀ f hc hf0 proof hA3 rfl rfl
    (hok 2 (by omega)) (hok 3 (by omega)) (hsch 2) (hsch 3) hst
  unfold checkAfterChallengesTensorMultiArity at hcheck ⊢
  simp only [Bool.and_eq_true] at hcheck ⊢
  rw [hst] at hcheck
  rw [← hα, ← hζ']
  obtain ⟨⟨⟨hz, htc⟩, hvc⟩, hco⟩ := hcheck
  refine ⟨⟨⟨hz, htc⟩, ?_⟩, hco⟩
  have htc' := htc
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at htc'
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hR : ∀ r, 3 + 1 + r + 1 = r + 5 := fun r => by omega
  refine verifyClaimsFromTensorMultiArity_joint s₀ f hc hf0 hs0 _ _ sys.fri claims
    proof.openingProof (j := 3) (by rw [hsch 3]; exact hS4) (by rw [hsch 3]; exact List.cons_ne_nil _ _)
    rfl ((claimValues_openingClaims_ne_nil'With (qlog := qlog)) sys proof hshape ζ)
    (hsch 4) (hok 4 (by omega)) ((ByteQueries.tensor_le_of_tensorCapOk htc).trans hfslots)
    (by
      rw [hshapeC, hact', hlog']
      exact pos_tensorChallenges_starkShape sys _ hact_ne proof.logDegrees)
    (fun r hr => ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ (by omega) (lt_of_le_of_lt htc'.1 (by norm_num)) hvc
  · rw [hR r]
    simp only [hms, shardChainUM, hr, ↓reduceIte]
  · rw [hR r, hsch (r + 5)]
    simp only [schedAtU, multiTail, schedAtM, hr, ↓reduceIte]
  · rw [hR r]
    exact hok (r + 5) (by omega)
  · rw [hR]
    simp only [hms, shardChainUM, lt_irrefl, ↓reduceIte]
  · rw [hR, hsch]
    simp only [schedAtU, multiTail, schedAtM, lt_irrefl, ↓reduceIte]
  · rw [hR]
    exact hok _ le_rfl

/-- **A shard**: from the states related after `γ`, the check of the shard that accepts with the
log-strict challenger accepts with the ideal challenger. -/
theorem shardUM_joint (hc : CouplingFacts .v6Batch l (unpinnedGrammarM P key sys) s₀ f)
    (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    {pre : BatchPreamble Goldilocks Digest} (hpre : PreOk sys P.bounds.toBounds pre)
    {β γ : GoldilocksExt3} {k : ℕ}
    (hk : k ≤ Admissible.boundsMax sys P.bounds) {hdr : ShardHeader Goldilocks Digest}
    (hh : pre.headers[k]? = some hdr) (H₁ : MerkleHasher Goldilocks Digest)
    (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest (prunedMmcs H₁).MultiProof
      (prunedMmcs H₂).MultiProof)
    {ms0 : ℕ → RawMsg} (h0 : ms0 0 = batchFirstMessage sys pre) (h1 : ms0 1 = [.ext β])
    {s : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (hA : RA .v6Batch l (unpinnedGrammarM P key sys) ms0 2 [.ext γ] s t)
    (h : shardOkTensorMultiArity (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l) sys
      (some s) β γ k hdr proof = true) :
    shardOkTensorMultiArity (prunedMmcs H₁) (prunedMmcs H₂) (idealChal s₀ f) sys t β γ k hdr
      proof = true :=
  shardUM_jointWith (qlog := Stark.quotientLog) (hc := hc) (hN := hN) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (hpre := hpre) (hk := hk) (hh := hh) (H₁ := H₁) (H₂ := H₂) (proof := proof) (h0 := h0) (h1 := h1) (hA := hA) (h := h)

end Shard

/-! ## The verdict -/

section Verdict

variable {σ σ' : Type}

/-- `verifyBatchTensorMultiArity_of_joint`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBatchTensorMultiArity_of_jointWith {qlog : Stark.Circuit Goldilocks → ℕ} (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest)
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (C' : Challenger σ' Goldilocks GoldilocksExt3 Digest) (init : σ) (init' : σ')
    (sys : System Goldilocks Digest)
    (b : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hb : (lcOfU C' init' sys b.preamble).1 = (lcOfU C init sys b.preamble).1)
    (hg : (lcOfU C' init' sys b.preamble).2.1 = (lcOfU C init sys b.preamble).2.1)
    (hsh : ∀ x ∈ (b.preamble.headers.toList.zip b.proofs.toList).zipIdx,
      shardOkTensorMultiArityWith qlog iM fM C sys (lcOfU C init sys b.preamble).2.2
          (lcOfU C init sys b.preamble).1 (lcOfU C init sys b.preamble).2.1
          x.2 x.1.1 x.1.2 = true →
        shardOkTensorMultiArityWith qlog iM fM C' sys (lcOfU C' init' sys b.preamble).2.2
          (lcOfU C init sys b.preamble).1 (lcOfU C init sys b.preamble).2.1
          x.2 x.1.1 x.1.2 = true)
    (h : verifyBatchTensorMultiArityWith qlog iM fM C init sys b = true) :
    verifyBatchTensorMultiArityWith qlog iM fM C' init' sys b = true := by
  have e : ∀ {τ : Type} (D : Challenger τ Goldilocks GoldilocksExt3 Digest) (i : τ),
      verifyBatchTensorMultiArityWith qlog iM fM D i sys b =
        ((b.preamble.headers.size != 0 && b.preamble.headers.size == b.proofs.size)
          && ((messagesAccumulator (lcOfU D i sys b.preamble).1 (lcOfU D i sys b.preamble).2.1
                (b.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (b.preamble.headers.toList.zip b.proofs.toList).zipIdx.all
              (fun x => shardOkTensorMultiArityWith qlog iM fM D sys (lcOfU D i sys b.preamble).2.2
                (lcOfU D i sys b.preamble).1 (lcOfU D i sys b.preamble).2.1 x.2 x.1.1 x.1.2)
            && b.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator (lcOfU D i sys b.preamble).1 (lcOfU D i sys b.preamble).2.1
                (b.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
              == 0)) := fun _ _ => rfl
  rw [e] at h ⊢
  rw [hb, hg]
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨hpre, ⟨hm, hall⟩, hsum⟩ := h
  exact ⟨hpre, ⟨hm, List.all_eq_true.mpr fun x hx => hsh x hx (List.all_eq_true.mp hall x hx)⟩,
    hsum⟩

/-- **The verdict of the variable-arity verifier reads the challenger through `β`, `γ` and the
shards.** -/
theorem verifyBatchTensorMultiArity_of_joint (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest)
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (C' : Challenger σ' Goldilocks GoldilocksExt3 Digest) (init : σ) (init' : σ')
    (sys : System Goldilocks Digest)
    (b : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hb : (lcOfU C' init' sys b.preamble).1 = (lcOfU C init sys b.preamble).1)
    (hg : (lcOfU C' init' sys b.preamble).2.1 = (lcOfU C init sys b.preamble).2.1)
    (hsh : ∀ x ∈ (b.preamble.headers.toList.zip b.proofs.toList).zipIdx,
      shardOkTensorMultiArity iM fM C sys (lcOfU C init sys b.preamble).2.2
          (lcOfU C init sys b.preamble).1 (lcOfU C init sys b.preamble).2.1
          x.2 x.1.1 x.1.2 = true →
        shardOkTensorMultiArity iM fM C' sys (lcOfU C' init' sys b.preamble).2.2
          (lcOfU C init sys b.preamble).1 (lcOfU C init sys b.preamble).2.1
          x.2 x.1.1 x.1.2 = true)
    (h : verifyBatchTensorMultiArity iM fM C init sys b = true) :
    verifyBatchTensorMultiArity iM fM C' init' sys b = true :=
  verifyBatchTensorMultiArity_of_jointWith (qlog := Stark.quotientLog) (iM := iM) (fM := fM) (C := C) (C' := C') (init := init) (init' := init') (sys := sys) (b := b) (hb := hb) (hg := hg) (hsh := hsh) (h := h)

end Verdict

/-! ## The walk -/

section Walk

/-- `unpinnedM_walk`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem unpinnedM_walkWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammarM P key sys) s₀ f)
    (b : Wire.Batch) (hpreOk : P.preambleOk sys b = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key)) sys b = true) :
    verifyBatchTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys b = true := by
  have hNA := noneAbsorbing_strictLog .v6Batch l
  have hN := boundsLE_boundsMax sys P.bounds
  obtain ⟨hshards, hhdr, hmsgs, hmlen⟩ :=
    Admissible.batchCoveredOk_spec (Profile.preambleOk_spec hpreOk).1
  set pre := b.preamble with hpre_def
  set m0 : RawMsg := batchFirstMessage sys pre
  rcases hlc : lookupChallenges (strictLog .v6Batch l)
      ((strictLog .v6Batch l).observeAll (some (v6BatchInit key)) m0) with ⟨β, γ, _ | sγ⟩
  · exfalso
    have := hNA.verifyBatchTensorMultiArity_of_lookup_noneWith (qlog := qlog) (prunedMmcs H₁) (prunedMmcs H₂)
      (some (v6BatchInit key)) sys b (by rw [hlc])
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  have hlc0 : lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre = (β, γ, some sγ) :=
    hlc
  have hs := hstrict
  have e : verifyBatchTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l)
      (some (v6BatchInit key)) sys b =
        ((pre.headers.size != 0 && pre.headers.size == b.proofs.size)
          && ((messagesAccumulator β γ
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pre.headers.toList.zip b.proofs.toList).zipIdx.all
              (fun x => shardOkTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
                (strictLog .v6Batch l) sys (some sγ) β γ x.2 x.1.1 x.1.2)
            && b.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator β γ
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0)) := by
    show ((pre.headers.size != 0 && pre.headers.size == b.proofs.size)
          && ((messagesAccumulator
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).1
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).2.1
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pre.headers.toList.zip b.proofs.toList).zipIdx.all
              (fun x => shardOkTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
                (strictLog .v6Batch l) sys
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).2.2
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).1
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).2.1
                x.2 x.1.1 x.1.2)
            && b.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).1
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).2.1
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0)) = _
    rw [hlc0]
  rw [e] at hs
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hs
  obtain ⟨⟨hH, hHP⟩, ⟨-, hall⟩, -⟩ := hs
  have hshard : ∀ k (hk : k < pre.headers.size), shardOkTensorMultiArityWith qlog (prunedMmcs H₁)
      (prunedMmcs H₂) (strictLog .v6Batch l) sys (some sγ) β γ k pre.headers[k]
      (b.proofs[k]'(by omega)) = true := fun k hk =>
    List.all_eq_true.mp hall ((pre.headers[k], b.proofs[k]'(by omega)), k)
      (mem_zip_zipIdx_of (Array.getElem?_eq_getElem hk)
      (Array.getElem?_eq_getElem (by omega)))
  have hshardFacts : ∀ k (hk : k < pre.headers.size),
      shapeOkWith qlog sys (b.proofs[k]'(by omega)) = true ∧
        pre.headers[k].active = (b.proofs[k]'(by omega)).active ∧
        pre.headers[k].logDegrees = (b.proofs[k]'(by omega)).logDegrees := by
    intro k hk
    have h := hshard k hk
    unfold shardOkTensorMultiArityWith at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hsh, ha⟩, -⟩, hl⟩, -⟩ := h
    exact ⟨hsh, beq_iff_eq.mp ha, beq_iff_eq.mp hl⟩
  have hPre : PreOk sys P.bounds.toBounds pre := by
    refine ⟨hshards, fun h hm => ?_, hmsgs, hmlen⟩
    obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hm
    obtain ⟨hsh, ha, hl⟩ := hshardFacts k hk
    exact (headerOk_ofWith (qlog := qlog)) hsh ha hl (hhdr _ hm).1 (hhdr _ hm).2
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hH
  obtain ⟨hsh0, ha0, hl0⟩ := hshardFacts 0 h0
  set proof0 := b.proofs[0]'(by omega)
  set claims0 := openingClaims sys proof0 0
  have hshape0 : claimShape claims0 = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) pre.headers[0].active
      pre.headers[0].logDegrees := by
    rw [claimShape_openingClaimsWith sys proof0 hsh0 0, ha0, hl0]
  have hok0 := roundOKUM_chain hN hNp key hPre (β := β) (γ := γ) (Nat.zero_le _) proof0
    (Array.getElem?_eq_getElem h0) hshape0
    ((claimValues_openingClaims_ne_nil'With (qlog := qlog)) sys proof0 hsh0 0)
    ((finalPoly_ne_of_shardOkTensorMultiArityWith (qlog := qlog)) (hshard 0 h0))
  have hsch0 := schedU_chain (T := multiTail) hN hNp key hPre
    (ms := shardChainUM m0 β γ 0 proof0 claims0 sys.fri) rfl (Nat.zero_le _) rfl
    (Array.getElem?_eq_getElem h0) hshape0
  have hinit := v6BatchInit_eq_absorbing key
  rw [hinit] at hlc
  obtain ⟨hβI, hγI, hA⟩ := prefixU_joint (G := unpinnedGrammarM P key sys)
    (ms := shardChainUM m0 β γ 0 proof0 claims0 sys.fri) s₀ f hc (by omega)
    (hok0 0 (by omega)) (hok0 1 (by omega)) (hsch0 0) (hsch0 1) hlc rfl
  have hβI' : (lcOfU (idealChal s₀ f) UStateTensor.init sys pre).1 = β := hβI
  have hγI' : (lcOfU (idealChal s₀ f) UStateTensor.init sys pre).2.1 = γ := hγI
  have hA' : RA .v6Batch l (unpinnedGrammarM P key sys)
      (shardChainUM m0 β γ 0 proof0 claims0 sys.fri)
      2 [.ext γ] sγ (lcOfU (idealChal s₀ f) UStateTensor.init sys pre).2.2 := hA
  refine (verifyBatchTensorMultiArity_of_jointWith (qlog := qlog)) (prunedMmcs H₁) (prunedMmcs H₂)
    (strictLog .v6Batch l) (idealChal s₀ f) (some (v6BatchInit key)) UStateTensor.init sys b
    (by rw [hlc0, hβI']) (by rw [hlc0, hγI']) ?_ hstrict
  intro x hx hsx
  rw [hlc0] at hsx ⊢
  obtain ⟨hxh, -⟩ := mem_zip_zipIdx hx
  have hk : x.2 < pre.headers.size := (Array.getElem?_eq_some_iff.mp hxh).1
  exact (shardUM_jointWith (qlog := qlog)) hc hN hNp hfslots hslots hPre
    ((Nat.le_of_lt hk).trans (hshards.trans hN.shards)) hxh H₁ H₂ x.1.2 rfl rfl hA' hsx

/-- **The walk of the variable-arity verifier.** The variable-arity batch verifier that accepts,
with the log-strict challenger of a log whose rounds carry the challenges of `f`, a batch passing
the profile's preamble checks accepts it with the ideal challenger of `f`. -/
theorem unpinnedM_walk {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammarM P key sys) s₀ f)
    (b : Wire.Batch) (hpreOk : P.preambleOk sys b = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchTensorMultiArity (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key)) sys b = true) :
    verifyBatchTensorMultiArity (prunedMmcs H₁) (prunedMmcs H₂)
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys b = true :=
  unpinnedM_walkWith (qlog := Stark.quotientLog) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (hc := hc) (b := b) (hpreOk := hpreOk) (H₁ := H₁) (H₂ := H₂) (hstrict := hstrict)

/-- `unpinnedGrammarFamM_walk`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem unpinnedGrammarFamM_walkWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key key' : Wire.Key}
    {sys : System Goldilocks Digest}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ d : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammarFam multiTail P key sys) s₀ f)
    (b : Wire.Batch) (hpreOk : P.preambleOk (sys.withFixedCommit d) b = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d) b = true) :
    verifyBatchTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init (sys.withFixedCommit d) b = true :=
  unpinnedM_walkWith (qlog := qlog) (sys := sys.withFixedCommit d) hNp hfslots hslots s₀
    (couplingFacts_of_agrees .v6Batch l
      (unpinnedGrammarFam_agrees key (boundsLE_boundsMax sys P.bounds) hNp hkey d) hc)
    b hpreOk H₁ H₂ hstrict

/-- **The walk of the variable-arity verifier for the family grammar and every member of the
family** `sys.withFixedCommit d`. -/
theorem unpinnedGrammarFamM_walk {P : Profile} {key key' : Wire.Key}
    {sys : System Goldilocks Digest}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ d : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammarFam multiTail P key sys) s₀ f)
    (b : Wire.Batch) (hpreOk : P.preambleOk (sys.withFixedCommit d) b = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchTensorMultiArity (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d) b = true) :
    verifyBatchTensorMultiArity (prunedMmcs H₁) (prunedMmcs H₂)
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init (sys.withFixedCommit d) b = true :=
  unpinnedGrammarFamM_walkWith (qlog := Stark.quotientLog) (hkey := hkey) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (d := d) (hc := hc) (b := b) (hpreOk := hpreOk) (H₁ := H₁) (H₂ := H₂) (hstrict := hstrict)

end Walk

/-! ## The transcript simulator -/

section Simulation

open ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3

/-- **The transcript simulator of the variable-arity byte-level batch check exists**, with at
most `S + 11` coordinate queries per byte-level query (`S` the profile's bound on the number of
shards), for every key whose bounds are below the characteristic. -/
theorem batchTranscriptSimulationM {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    BatchTranscriptSimulation P key sys s₀ fslots slots 64
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11) := by
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props multiTail P key sys
  have hcoup := PinnedSim.coupling_of (fslots := fslots) (slots := slots) (s₀ := s₀) h₁ h₂ h₃
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatch P key sys
  refine ⟨verifyM, StrictAcceptsBatch P key sys,
    prefixDigest (unpinnedGrammarM P key sys).initBytes, hv, hfaith,
    ⟨simulator DigestWords.digestWords .v6Batch (unpinnedGrammarM P key sys) s₀
      (prefixDigest (unpinnedGrammarM P key sys).initBytes) _ _ ?_⟩⟩
  intro l st l' L b hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [↓reduceIte] at hs
  simp only [hma, ↓reduceIte]
  unfold batchTensorMultiArityPrunedSpongeAccepts batchTensorMultiArityPrunedAccepts
  exact unpinnedM_walk hNp hfslots hslots s₀ (hcoup l st l' L f hr hco hb hb' hf) b hs.1 _ _ hs.2

/-- **The transcript simulator of the variable-arity batch check, with its squeeze queries**: at
most `S + 11` coordinate queries, at most `5` of them coordinates of squeeze queries, per
byte-level query. -/
theorem batchTranscriptSimulationSqM {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    BatchTranscriptSimulationSq P key sys s₀ fslots slots 64
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11)
      5 := by
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props multiTail P key sys
  have hcoup := PinnedSim.coupling_of (fslots := fslots) (slots := slots) (s₀ := s₀) h₁ h₂ h₃
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatch P key sys
  refine ⟨verifyM, StrictAcceptsBatch P key sys,
    prefixDigest (unpinnedGrammarM P key sys).initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Batch (unpinnedGrammarM P key sys) s₀
      (prefixDigest (unpinnedGrammarM P key sys).initBytes) _ _ ?_,
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x⟩
  intro l st l' L b hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [↓reduceIte] at hs
  simp only [hma, ↓reduceIte]
  unfold batchTensorMultiArityPrunedSpongeAccepts batchTensorMultiArityPrunedAccepts
  exact unpinnedM_walk hNp hfslots hslots s₀ (hcoup l st l' L f hr hco hb hb' hf) b hs.1 _ _ hs.2

end Simulation

end Cryptix.CertiFRI.P3.UnpinnedWalk
