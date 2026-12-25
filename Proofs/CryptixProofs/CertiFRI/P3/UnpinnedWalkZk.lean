import CryptixProofs.CertiFRI.P3.UnpinnedWalk
import CryptixProofs.CertiFRI.P3.PinnedWalkMultiFri
import CryptixProofs.CertiFRI.P3.ByteFaithfulZk
import CryptixProofs.CertiFRI.P3.TranscriptSimZk
import CryptixProofs.CertiFRI.Exec.Stark.HidingUnprune

/-!
# The hiding batch verifier under the log-strict and the ideal challenger

The transcript of the hiding verifier `Stark.verifyBatchTensorMultiArityZk` is that of the
variable-arity verifier without stage-1 pinning: nothing hiding-specific is absorbed, and the
salts are not observed. Only the opening shape changes: the claimed values and the folding rounds
of a shard are those of the hiding shape `hidingShape sys 3 prm active logDegrees` of its header
(the randomizer and the mask add opened values, not rounds). The challenger starts from the
`v6-zk` seed (`v6ZkBatchInit`).

| round | message | samples |
|---|---|---|
| `0` | `batchFirstMessage sys preamble` | `β` |
| `1` | `[ext β]` | `γ` |
| `2` | `[ext γ, observeNat k] ++ secondMessage proof` | `α` |
| `3` | `[digest quotientCommit]` | `ζ` |
| `4` | the claimed values of `openingClaimsZk` | `kCol + kOpen` extension elements |
| `5 + r`, `r < R` | `[digest commit_r]`, then the witness if `commitPowBits ≠ 0` | a word if `commitPowBits ≠ 0`, the folding challenge |
| `5 + R` | `finalMessageMulti arities finalPoly`, then the witness if `queryPowBits ≠ 0` | a word if `queryPowBits ≠ 0`, `numQueries` words |

with `arities = scheduleOfShape sys.fri shape`, `R` its length, `shape` the hiding shape.

## Main results

* `zkGrammar P key sys`, with the three facts the coupling reads (`zkGrammar_props`);
* `roundOKZ_chain`: the grammar parses every round of the chain of a shard (`shardChainZ`);
* `shardZ_joint`, `zk_walk`: **the hiding batch verifier that accepts with the log-strict
  challenger of a log whose rounds carry the challenges of `f` accepts with the ideal challenger
  of `f`**, for any commitment schemes, on every batch within the size bounds;
* `batchTranscriptSimulationZk`: the transcript simulator of the hiding byte-level batch check
  `Profile.batchCheckZkOf` of a variable-arity profile, with at most `S + 11` coordinate queries,
  at most `5` of them coordinates of squeeze queries, per byte-level query, for the ideal hiding
  verifier `batchTensorMultiArityPrunedSpongeAcceptsZk` with the salt embedding
  `TranscriptSimZk.saltEmbed`.
-/

namespace Cryptix.CertiFRI.P3.UnpinnedWalkZk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Fri Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling
open ByteTranscript PinnedWalk PinnedWalkMulti UnpinnedWalk Cryptix.CertiFRI.P3.Wire

/-! ## The grammar -/

section Grammar

variable (P : Profile) (key : ZkKey) (sys : System Goldilocks Digest)

/-- The hiding opening shape of the shard whose chain begins with the rounds `hist`: the hiding
shape of the header of the shard that round `2` names, in the preamble that round `0` encodes. -/
noncomputable def histShapeZ (hist : List RawMsg) : ClaimShape :=
  match (decodePre P sys (hist.getD 0 [])).bind
      (fun pre => pre.headers[shardOf P sys (hist.getD 2 [])]?) with
  | none => []
  | some h => hidingShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      key.hidingParams h.active h.logDegrees

/-- The samples of round `j` of a hiding shard with opening shape `shape`. -/
def schedAtZ (params : FriParams) (shape : ClaimShape) : ℕ → List Bool
  | 0 | 1 | 2 | 3 => [true]
  | 4 => List.replicate (tensorCount params shape) true
  | j + 5 => schedAtM params shape (j + 6)

/-- The kinds of the message of round `j ≥ 1` of a hiding shard with opening shape `shape`. -/
def KindsAtZ (params : FriParams) (shape : ClaimShape) : ℕ → List (Fin 3) → Prop
  | 0, _ => False
  | 1, ks => ks = [1]
  | 2, ks => ∃ n, ks = 1 :: 0 :: 2 :: List.replicate n 1
  | 3, ks => ks = [2]
  | 4, ks => ks ≠ [] ∧ ks = List.replicate ks.length 1
  | j + 5, ks => KindsAtM params shape (j + 6) ks

/-- The messages the grammar admits after the rounds `hist`. -/
def ValidZ (hist : List RawMsg) (m : RawMsg) : Prop :=
  if hist.length = 0 then
    ∃ pre, PreOk sys P.bounds.toBounds pre ∧ m = batchFirstMessage sys pre
  else KindsAtZ sys.fri (histShapeZ P key sys hist) hist.length (m.map obs3Kind)

open Classical in
/-- **The grammar of the hiding batch verifier.** -/
noncomputable def zkGrammar : Grammar where
  initBytes := (v6ZkBatchInit key).input
  parse hist bytes :=
    if h : ∃ m, ValidZ P key sys hist m ∧ obs3ListBytes m = bytes then some (Classical.choose h)
    else none
  sched L := match L.length with
    | 0 => []
    | j + 1 => schedAtZ sys.fri (histShapeZ P key sys L) j
  maxDigests := P.bounds.shards + 1

theorem zkGrammar_maxDigests : (zkGrammar P key sys).maxDigests = P.bounds.shards + 1 :=
  rfl

theorem zkGrammar_initBytes_size : 32 ≤ (zkGrammar P key sys).initBytes.size := by
  show 32 ≤ (v6ZkBatchInit key).input.size
  unfold v6ZkBatchInit
  show 32 ≤ ([observeNat 3, observeNat 2, .digest key.key.vkDigest].foldl ChallengerState.observe3
    (ChallengerState.new (v6ZkSeed key))).input.size
  simp only [List.foldl_cons, List.foldl_nil, observe3_eq, ChallengerState.observeBytes,
    ByteArray.size_append, obs3Bytes, digest_toBytes_size]
  omega

theorem zkGrammar_sched (ms : ℕ → RawMsg) (i : ℕ) :
    (zkGrammar P key sys).sched (histOf ms (i + 1)) =
      schedAtZ sys.fri (histShapeZ P key sys (histOf ms (i + 1))) i := by
  show (match (histOf ms (i + 1)).length with
    | 0 => []
    | j + 1 => schedAtZ sys.fri (histShapeZ P key sys (histOf ms (i + 1))) j) = _
  rw [length_histOf]

theorem kindsAtZ_unique {params : FriParams} {shape : ClaimShape} {j : ℕ} {ks ks' : List (Fin 3)}
    (h : KindsAtZ params shape j ks) (h' : KindsAtZ params shape j ks')
    (hw : kindsWidth ks = kindsWidth ks') : ks = ks' := by
  rcases j with _ | _ | _ | _ | _ | j
  · exact h.elim
  · simp only [KindsAtZ] at h h'
    rw [h, h']
  · simp only [KindsAtZ] at h h'
    obtain ⟨n, rfl⟩ := h
    obtain ⟨n', rfl⟩ := h'
    simp only [kindsWidth_cons, kindsWidth_replicate, kindWidth_one, kindWidth_zero,
      kindWidth_two] at hw
    have : n = n' := by omega
    rw [this]
  · simp only [KindsAtZ] at h h'
    rw [h, h']
  · simp only [KindsAtZ] at h h'
    replace h := h.2
    replace h' := h'.2
    have hl : ks.length = ks'.length := by
      rw [h, h'] at hw
      simp only [kindsWidth_replicate, kindWidth_one] at hw
      omega
    rw [h, h', hl]
  · exact kindsAtM_unique (j := j + 6) h h' hw

theorem kindsAtZ_nil {params : FriParams} {shape : ClaimShape} :
    ∀ j, ¬ KindsAtZ params shape j []
  | 0, h => h
  | 1, h => by cases h
  | 2, h => by obtain ⟨n, hn⟩ := h; cases hn
  | 3, h => by cases h
  | 4, h => h.1 rfl
  | j + 5, h => kindsAtM_nil (j + 6) h

variable {P sys}

/-- **The admitted messages are determined by their bytes.** -/
theorem validZ_unique {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N) (hNp : N < Goldilocks.order)
    {hist : List RawMsg} {m m' : RawMsg} (h : ValidZ P key sys hist m)
    (h' : ValidZ P key sys hist m') (e : obs3ListBytes m = obs3ListBytes m') : m = m' := by
  unfold ValidZ at h h'
  split_ifs at h h' with h0
  · obtain ⟨pre, hpre, rfl⟩ := h
    obtain ⟨pre', hpre', rfl⟩ := h'
    rw [batchFirstMessage_bytes_injective hNp hN hpre hpre' e]
  · have hk := kindsAtZ_unique h h' (by rw [← size_obs3ListBytes, ← size_obs3ListBytes, e])
    exact obs3ListBytes_injective hk e

open Classical in
theorem zkGrammar_parse {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {hist : List RawMsg} {m : RawMsg} (h : ValidZ P key sys hist m) :
    (zkGrammar P key sys).parse hist (obs3ListBytes m) = some m := by
  show (if h : ∃ m', ValidZ P key sys hist m' ∧ obs3ListBytes m' = obs3ListBytes m then
    some (Classical.choose h) else none) = some m
  split
  · next hex =>
    exact congrArg some (validZ_unique key hN hNp (Classical.choose_spec hex).1 h
      (Classical.choose_spec hex).2)
  · next hex => exact absurd ⟨m, h, rfl⟩ hex

open Classical in
theorem zkGrammar_parse_spec {hist : List RawMsg} {b : ByteArray} {m : RawMsg}
    (h : (zkGrammar P key sys).parse hist b = some m) :
    ValidZ P key sys hist m ∧ obs3ListBytes m = b := by
  change (if h : ∃ m', ValidZ P key sys hist m' ∧ obs3ListBytes m' = b then
    some (Classical.choose h) else none) = some m at h
  split at h
  · next hex =>
    cases h
    exact Classical.choose_spec hex
  · cases h

variable (P sys) in
/-- The properties of the grammar the coupling of the transcript simulator reads. -/
theorem zkGrammar_props :
    32 ≤ (zkGrammar P key sys).initBytes.size ∧
      (∀ hist b b' m, (zkGrammar P key sys).parse hist b = some m →
        (zkGrammar P key sys).parse hist b' = some m → b = b') ∧
      ∀ hist, hist ≠ [] → (zkGrammar P key sys).parse hist ByteArray.empty = none := by
  refine ⟨zkGrammar_initBytes_size P key sys, fun hist b b' m h h' =>
    (zkGrammar_parse_spec key h).2.symm.trans (zkGrammar_parse_spec key h').2, fun hist hne => ?_⟩
  cases hp : (zkGrammar P key sys).parse hist ByteArray.empty with
  | none => rfl
  | some m =>
    exfalso
    obtain ⟨hv, hb⟩ := zkGrammar_parse_spec key hp
    obtain rfl := eq_nil_of_obs3ListBytes_empty hb
    have hl : hist.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.mp h0)
    unfold ValidZ at hv
    simp only [hl, ↓reduceIte, List.map_nil] at hv
    exact kindsAtZ_nil _ hv

end Grammar

/-! ## The chain of a shard -/

section Chain

/-- **The chain of shard `k`** of the hiding batch verifier. -/
def shardChainZ (m0 : RawMsg) (β γ : GoldilocksExt3) (k : ℕ) {IP CP : Type}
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

variable {P : Profile} {sys : System Goldilocks Digest} (key : ZkKey)
  (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
  (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
include hN hNp

theorem histShapeZ_chain {pre : BatchPreamble Goldilocks Digest}
    (hpre : PreOk sys P.bounds.toBounds pre) {ms : ℕ → RawMsg}
    (h0 : ms 0 = batchFirstMessage sys pre) {k : ℕ} (hk : k ≤ Admissible.boundsMax sys P.bounds)
    {γ : GoldilocksExt3}
    {rest : RawMsg} (h2 : ms 2 = .ext γ :: observeNat k :: rest)
    {hdr : ShardHeader Goldilocks Digest} (hh : pre.headers[k]? = some hdr) {n : ℕ}
    (hn : 3 ≤ n) :
    histShapeZ P key sys (histOf ms n) =
      hidingShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        key.hidingParams hdr.active hdr.logDegrees := by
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
  unfold histShapeZ
  rw [hg 0 (by omega), hg 2 (by omega), hdec, Option.bind_some, hsh, hh]

theorem schedZ_chain {pre : BatchPreamble Goldilocks Digest}
    (hpre : PreOk sys P.bounds.toBounds pre) {ms : ℕ → RawMsg}
    (h0 : ms 0 = batchFirstMessage sys pre) {k : ℕ} (hk : k ≤ Admissible.boundsMax sys P.bounds)
    {γ : GoldilocksExt3}
    {rest : RawMsg} (h2 : ms 2 = .ext γ :: observeNat k :: rest)
    {hdr : ShardHeader Goldilocks Digest} (hh : pre.headers[k]? = some hdr)
    {shape : ClaimShape}
    (hshape : shape = hidingShape sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) key.hidingParams hdr.active hdr.logDegrees) (i : ℕ) :
    (zkGrammar P key sys).sched (histOf ms (i + 1)) = schedAtZ sys.fri shape i := by
  rw [zkGrammar_sched]
  rcases i with _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [histShapeZ_chain key hN hNp hpre h0 hk h2 hh (by omega), hshape]

theorem roundOKZ_chain {pre : BatchPreamble Goldilocks Digest}
    (hpre : PreOk sys P.bounds.toBounds pre)
    {β γ : GoldilocksExt3} {k : ℕ} (hk : k ≤ Admissible.boundsMax sys P.bounds) {IP CP : Type}
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    {claims : Array (CommitmentOpening GoldilocksExt3 Digest)}
    {hdr : ShardHeader Goldilocks Digest} (hh : pre.headers[k]? = some hdr)
    (hshape : claimShape claims = hidingShape sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) key.hidingParams hdr.active hdr.logDegrees)
    (hvne : (claimValues claims).toList ≠ []) (hfne : proof.openingProof.finalPoly.size ≠ 0)
    (i : ℕ) (hi : i ≤ roundsM sys.fri (claimShape claims) + 5) :
    RoundOK (zkGrammar P key sys)
      (shardChainZ (batchFirstMessage sys pre) β γ k proof claims sys.fri) i := by
  set ms := shardChainZ (batchFirstMessage sys pre) β γ k proof claims sys.fri with hms
  have hval : ValidZ P key sys (histOf ms i) (ms i) := by
    unfold ValidZ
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
    · rw [histShapeZ_chain key hN hNp hpre rfl (by omega) rfl hh (by omega), ← hshape]
      show KindsAtM sys.fri (claimShape claims) (j + 6) ((ms (j + 5)).map obs3Kind)
      simp only [KindsAtM, ms, shardChainZ]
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
  refine ⟨zkGrammar_parse key hN hNp hval, ?_⟩
  rw [length_digestsIn, zkGrammar_maxDigests]
  unfold ValidZ at hval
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
  · rw [histShapeZ_chain key hN hNp hpre rfl (by omega) rfl hh (by omega), ← hshape] at hval
    change KindsAtM sys.fri (claimShape claims) (j + 6) _ at hval
    simp only [KindsAtM] at hval
    by_cases hj : j < roundsM sys.fri (claimShape claims)
    · simp only [hj, ↓reduceIte] at hval
      rw [hval]; split <;> simp
    · simp only [hj, ↓reduceIte] at hval
      obtain ⟨-, -, a, ha⟩ := hval
      rw [ha]; split <;> simp [hc1, hc0]

end Chain

end Cryptix.CertiFRI.P3.UnpinnedWalkZk
