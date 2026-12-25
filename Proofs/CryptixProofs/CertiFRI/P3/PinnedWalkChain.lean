import CryptixProofs.CertiFRI.P3.PinnedWalkGrammar
import CryptixProofs.CertiFRI.P3.PinnedWalkStark

/-!
# The chain of a shard, read by the grammar

`shardChain`: the messages of the rounds of shard `k` of the pinned batch verifier
(`P3/PinnedWalkGrammar.lean` lists them), for the first message `m0`, the claimed values `pm`,
the lookup challenges `β`, `γ` and the opening claims `claims` of the shard.

For a preamble within the size bounds, a shard position the bounds allow, and opening claims of
the pinned shape of the shard's header:

* `histShape_chain`: the grammar reads the opening shape of the shard off rounds `0` and `3`;
* `sched_chain`: the grammar schedules round `i` as `schedAt` of that shape;
* `roundOK_chain`: the grammar parses every round of the chain, and no round has more digests
  than `maxDigests`.
-/

namespace Cryptix.CertiFRI.P3.PinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript

/-- **The chain of shard `k`.** -/
def shardChain (m0 pm : RawMsg) (β γ : GoldilocksExt3) (k : ℕ) {IP CP : Type}
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) (params : FriParams) :
    ℕ → RawMsg
  | 0 => m0
  | 1 => pm
  | 2 => [.ext β]
  | 3 => .ext γ :: observeNat k :: secondMessage proof
  | 4 => [.digest proof.quotientCommit]
  | 5 => (claimValues claims).toList.map .ext
  | j + 6 =>
    if j < numRounds params (claimShape claims) then
      .digest (proof.openingProof.commitPhaseCommits.getD j default) ::
        (if params.commitPowBits = 0 then [] else
          [.base (proof.openingProof.commitPowWitnesses.getD j 0)])
    else finalMessage (numRounds params (claimShape claims)) proof.openingProof.finalPoly ++
      (if params.queryPowBits = 0 then [] else [.base proof.openingProof.queryPowWitness])

theorem length_digestsIn : ∀ m : RawMsg,
    (Cryptix.CertiFRI.Exec.digestsIn m).length = (m.map obs3Kind).count 2
  | [] => rfl
  | o :: m => by
    cases o with
    | base a =>
      show (Cryptix.CertiFRI.Exec.digestsIn m).length = List.count 2 ((0 : Fin 3) :: m.map obs3Kind)
      rw [length_digestsIn m, List.count_cons_of_ne (show (0 : Fin 3) ≠ 2 by decide)]
    | ext e =>
      show (Cryptix.CertiFRI.Exec.digestsIn m).length = List.count 2 ((1 : Fin 3) :: m.map obs3Kind)
      rw [length_digestsIn m, List.count_cons_of_ne (show (1 : Fin 3) ≠ 2 by decide)]
    | digest d =>
      show (Cryptix.CertiFRI.Exec.digestsIn m).length + 1 = List.count 2 ((2 : Fin 3) :: m.map obs3Kind)
      rw [length_digestsIn m, List.count_cons_self]

theorem kinds_map_ext (l : List GoldilocksExt3) :
    ((l.map Observation.ext : RawMsg).map obs3Kind) =
      List.replicate ((l.map Observation.ext : RawMsg).map obs3Kind).length 1 := by
  simp [List.map_map, Function.comp_def, obs3Kind, List.map_const']

variable {P : Profile} {sys : System Goldilocks Digest}
  (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
  (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
include hN hNp

theorem histShape_chain {pre : BatchPreamble Goldilocks Digest}
    (hpre : PreOk sys P.bounds.toBounds pre) {ms : ℕ → RawMsg}
    (h0 : ms 0 = batchFirstMessage sys pre) {k : ℕ} (hk : k ≤ Admissible.boundsMax sys P.bounds)
    {γ : GoldilocksExt3}
    {rest : RawMsg} (h3 : ms 3 = .ext γ :: observeNat k :: rest)
    {hdr : ShardHeader Goldilocks Digest} (hh : pre.headers[k]? = some hdr) {n : ℕ}
    (hn : 4 ≤ n) :
    histShape P sys (histOf ms n) =
      starkShapePinned sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        hdr.active hdr.logDegrees := by
  have hg : ∀ j < n, (histOf ms n).getD j [] = ms j := by
    intro j hj
    rw [histOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  have hdec : decodePre P sys (ms 0) = some pre := by
    rw [h0]
    exact batchVariant_dec0 (EF := GoldilocksExt3) goldilocksBase_refines_fp3 hN
      (Fp3Model.natCast_inj_le hNp) hpre
  have hsh : shardOf P sys (ms 3) = k := by
    rw [h3]
    exact batchVariant_shard (EF := GoldilocksExt3) goldilocksBase_refines_fp3 sys
      P.bounds.toBounds (Fp3Model.natCast_inj_le hNp) γ hk rest
  unfold histShape
  rw [hg 0 (by omega), hg 3 (by omega), hdec, Option.bind_some, hsh, hh]

variable (key : Wire.Key)

theorem sched_chain {pre : BatchPreamble Goldilocks Digest}
    (hpre : PreOk sys P.bounds.toBounds pre) {ms : ℕ → RawMsg}
    (h0 : ms 0 = batchFirstMessage sys pre) {k : ℕ} (hk : k ≤ Admissible.boundsMax sys P.bounds)
    {γ : GoldilocksExt3}
    {rest : RawMsg} (h3 : ms 3 = .ext γ :: observeNat k :: rest)
    {hdr : ShardHeader Goldilocks Digest} (hh : pre.headers[k]? = some hdr)
    {shape : ClaimShape}
    (hshape : shape = starkShapePinned sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) hdr.active hdr.logDegrees) (i : ℕ) :
    (pinnedGrammar P key sys).sched (histOf ms (i + 1)) = schedAt sys.fri shape i := by
  rw [pinnedGrammar_sched]
  rcases i with _ | _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [histShape_chain hN hNp hpre h0 hk h3 hh (by omega), hshape]

theorem roundOK_chain {pre : BatchPreamble Goldilocks Digest}
    (hpre : PreOk sys P.bounds.toBounds pre) {pm : RawMsg} (hpm : ∀ o ∈ pm, obs3Kind o = 1)
    (hpmne : pm ≠ [])
    {β γ : GoldilocksExt3} {k : ℕ} (hk : k ≤ Admissible.boundsMax sys P.bounds) {IP CP : Type}
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    {claims : Array (CommitmentOpening GoldilocksExt3 Digest)}
    {hdr : ShardHeader Goldilocks Digest} (hh : pre.headers[k]? = some hdr)
    (hshape : claimShape claims = starkShapePinned sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) hdr.active hdr.logDegrees)
    (hvne : (claimValues claims).toList ≠ []) (hfne : proof.openingProof.finalPoly.size ≠ 0) (i : ℕ)
    (hi : i ≤ numRounds sys.fri (claimShape claims) + 6) :
    RoundOK (pinnedGrammar P key sys)
      (shardChain (batchFirstMessage sys pre) pm β γ k proof claims sys.fri) i := by
  set ms := shardChain (batchFirstMessage sys pre) pm β γ k proof claims sys.fri with hms
  have hval : Valid P sys (histOf ms i) (ms i) := by
    unfold Valid
    rw [length_histOf]
    rcases i with _ | i
    · simp only [↓reduceIte]
      exact ⟨pre, hpre, rfl⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rcases i with _ | _ | _ | _ | _ | j
    · show pm.map obs3Kind ≠ [] ∧ pm.map obs3Kind = List.replicate (pm.map obs3Kind).length 1
      refine ⟨fun h => hpmne (List.map_eq_nil_iff.mp h), ?_⟩
      refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx => ?_⟩
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
      exact hpm o ho
    · rfl
    · show ∃ n, (Observation.ext γ :: observeNat k :: secondMessage proof).map obs3Kind =
        1 :: 0 :: 2 :: List.replicate n 1
      refine ⟨proof.intermediateAccumulators.size, ?_⟩
      rw [List.map_cons, List.map_cons, secondMessage_kinds, obs3Kind_observeNat]
      rfl
    · rfl
    · exact ⟨fun h => hvne (List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp h)), kinds_map_ext _⟩
    · rw [histShape_chain hN hNp hpre rfl (by omega) rfl hh (by omega), ← hshape]
      show KindsAt sys.fri (claimShape claims) (j + 6) ((ms (j + 6)).map obs3Kind)
      simp only [KindsAt, ms, shardChain]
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
  refine ⟨pinnedGrammar_parse key hN hNp hval, ?_⟩
  rw [length_digestsIn, pinnedGrammar_maxDigests]
  unfold Valid at hval
  rw [length_histOf] at hval
  have hc1 : ∀ n, (List.replicate n (1 : Fin 3)).count 2 = 0 := fun n =>
    List.count_eq_zero.mpr fun h => by simp [List.mem_replicate] at h
  have hc0 : ∀ n, (List.replicate n (0 : Fin 3)).count 2 = 0 := fun n =>
    List.count_eq_zero.mpr fun h => by simp [List.mem_replicate] at h
  rcases i with _ | _ | _ | _ | _ | _ | j
  · rw [← length_digestsIn]
    exact (digestsIn_batchFirstMessage_le sys P.bounds.toBounds hpre.shards).trans le_rfl
  all_goals simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hval
  · rw [hval.2, hc1]; omega
  · rw [hval]; simp
  · obtain ⟨n, hn⟩ := hval
    rw [hn]; simp [hc1]
  · rw [hval]; simp
  · rw [hval.2, hc1]; omega
  · rw [histShape_chain hN hNp hpre rfl (by omega) rfl hh (by omega), ← hshape] at hval
    simp only [KindsAt] at hval
    by_cases hj : j < numRounds sys.fri (claimShape claims)
    · simp only [hj, ↓reduceIte] at hval
      rw [hval]; split <;> simp
    · simp only [hj, ↓reduceIte] at hval
      obtain ⟨-, -, a, ha⟩ := hval
      rw [ha]; split <;> simp [hc1, hc0]

end Cryptix.CertiFRI.P3.PinnedWalk
