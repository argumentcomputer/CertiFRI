import CryptixProofs.CertiFRI.P3.UnpinnedWalkGrammar

/-!
# The chain of a shard of the binary batch verifier, read by the grammar

`shardChainU`: the messages of the rounds of shard `k` of `Stark.verifyBatchTensor`
(`P3/UnpinnedWalkGrammar.lean` lists them), for the first message `m0`, the lookup challenges
`β`, `γ` and the opening claims `claims` of the shard.

For a preamble within the size bounds, a shard position the bounds allow, and opening claims of
the shape of the shard's header:

* `histShapeU_chain`: the grammar reads the opening shape of the shard off rounds `0` and `2`;
* `schedU_chain`: the grammar schedules round `i` as `schedAtU` of that shape;
* `roundOKU_chain`: the grammar parses every round of the chain, and no round has more digests
  than `maxDigests`.
-/

namespace Cryptix.CertiFRI.P3.UnpinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript
open PinnedWalk

/-- **The chain of shard `k`.** -/
def shardChainU (m0 : RawMsg) (β γ : GoldilocksExt3) (k : ℕ) {IP CP : Type}
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) (params : FriParams) :
    ℕ → RawMsg
  | 0 => m0
  | 1 => [.ext β]
  | 2 => .ext γ :: observeNat k :: secondMessage proof
  | 3 => [.digest proof.quotientCommit]
  | 4 => (claimValues claims).toList.map .ext
  | j + 5 =>
    if j < numRounds params (claimShape claims) then
      .digest (proof.openingProof.commitPhaseCommits.getD j default) ::
        (if params.commitPowBits = 0 then [] else
          [.base (proof.openingProof.commitPowWitnesses.getD j 0)])
    else finalMessage (numRounds params (claimShape claims)) proof.openingProof.finalPoly ++
      (if params.queryPowBits = 0 then [] else [.base proof.openingProof.queryPowWitness])

variable {T : FriTail} {P : Profile} {sys : System Goldilocks Digest}
  (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
  (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
include hN hNp

theorem histShapeU_chain {pre : BatchPreamble Goldilocks Digest}
    (hpre : PreOk sys P.bounds.toBounds pre) {ms : ℕ → RawMsg}
    (h0 : ms 0 = batchFirstMessage sys pre) {k : ℕ} (hk : k ≤ Admissible.boundsMax sys P.bounds)
    {γ : GoldilocksExt3}
    {rest : RawMsg} (h2 : ms 2 = .ext γ :: observeNat k :: rest)
    {hdr : ShardHeader Goldilocks Digest} (hh : pre.headers[k]? = some hdr) {n : ℕ}
    (hn : 3 ≤ n) :
    histShapeU P sys (histOf ms n) =
      starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        hdr.active hdr.logDegrees := by
  have hg : ∀ j < n, (histOf ms n).getD j [] = ms j := by
    intro j hj
    rw [histOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  have hdec : decodePre P sys (ms 0) = some pre := by
    rw [h0]
    exact batchVariant_dec0 (EF := GoldilocksExt3) goldilocksBase_refines_fp3 hN
      (Fp3Model.natCast_inj_le hNp) hpre
  have hsh : shardOf P sys (ms 2) = k := by
    rw [h2]
    exact batchVariant_shard (EF := GoldilocksExt3) goldilocksBase_refines_fp3 sys
      P.bounds.toBounds (Fp3Model.natCast_inj_le hNp) γ hk rest
  unfold histShapeU
  rw [hg 0 (by omega), hg 2 (by omega), hdec, Option.bind_some, hsh, hh]

variable (key : Wire.Key)

theorem schedU_chain {pre : BatchPreamble Goldilocks Digest}
    (hpre : PreOk sys P.bounds.toBounds pre) {ms : ℕ → RawMsg}
    (h0 : ms 0 = batchFirstMessage sys pre) {k : ℕ} (hk : k ≤ Admissible.boundsMax sys P.bounds)
    {γ : GoldilocksExt3}
    {rest : RawMsg} (h2 : ms 2 = .ext γ :: observeNat k :: rest)
    {hdr : ShardHeader Goldilocks Digest} (hh : pre.headers[k]? = some hdr)
    {shape : ClaimShape}
    (hshape : shape = starkShape sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) hdr.active hdr.logDegrees) (i : ℕ) :
    (unpinnedGrammarWith T P key sys).sched (histOf ms (i + 1)) = schedAtU T sys.fri shape i := by
  rw [unpinnedGrammarWith_sched]
  rcases i with _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [histShapeU_chain hN hNp hpre h0 hk h2 hh (by omega), hshape]

omit hN hNp in
theorem kinds_secondMessage_cons {IP CP : Type} (γ : GoldilocksExt3) (k : ℕ)
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP) :
    ((.ext γ :: observeNat k :: secondMessage proof : RawMsg).map obs3Kind) =
      1 :: 0 :: 2 :: List.replicate proof.intermediateAccumulators.size 1 := by
  rw [List.map_cons, List.map_cons, secondMessage_kinds, obs3Kind_observeNat]
  rfl

theorem roundOKU_chain {pre : BatchPreamble Goldilocks Digest}
    (hpre : PreOk sys P.bounds.toBounds pre)
    {β γ : GoldilocksExt3} {k : ℕ} (hk : k ≤ Admissible.boundsMax sys P.bounds) {IP CP : Type}
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    {claims : Array (CommitmentOpening GoldilocksExt3 Digest)}
    {hdr : ShardHeader Goldilocks Digest} (hh : pre.headers[k]? = some hdr)
    (hshape : claimShape claims = starkShape sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) hdr.active hdr.logDegrees)
    (hvne : (claimValues claims).toList ≠ []) (hfne : proof.openingProof.finalPoly.size ≠ 0) (i : ℕ)
    (hi : i ≤ numRounds sys.fri (claimShape claims) + 5) :
    RoundOK (unpinnedGrammar P key sys)
      (shardChainU (batchFirstMessage sys pre) β γ k proof claims sys.fri) i := by
  set ms := shardChainU (batchFirstMessage sys pre) β γ k proof claims sys.fri with hms
  have hval : ValidU binaryTail P sys (histOf ms i) (ms i) := by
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
      show KindsAt sys.fri (claimShape claims) (j + 6) ((ms (j + 5)).map obs3Kind)
      simp only [KindsAt, ms, shardChainU]
      by_cases hj : j < numRounds sys.fri (claimShape claims)
      · simp only [hj, ↓reduceIte, List.map_cons]
        split <;> rfl
      · have hj' : j = numRounds sys.fri (claimShape claims) := by omega
        simp only [hj, ↓reduceIte]
        refine ⟨hj', ?_, proof.openingProof.finalPoly.size, ?_⟩
        · intro h
          have hl := congrArg List.length h
          simp only [List.map_append, List.length_append, List.length_map, finalMessage,
            Array.length_toList, List.length_replicate, List.length_nil] at hl
          omega
        rw [List.map_append, finalMessage_kinds]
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
    change KindsAt sys.fri (claimShape claims) (j + 6) _ at hval
    simp only [KindsAt] at hval
    by_cases hj : j < numRounds sys.fri (claimShape claims)
    · simp only [hj, ↓reduceIte] at hval
      rw [hval]; split <;> simp
    · simp only [hj, ↓reduceIte] at hval
      obtain ⟨-, -, a, ha⟩ := hval
      rw [ha]; split <;> simp [hc1, hc0]

end Cryptix.CertiFRI.P3.UnpinnedWalk
