import CryptixProofs.CertiFRI.P3.UnpinnedWalkZkWalk
import CryptixProofs.CertiFRI.P3.ByteFaithfulZkSingle

/-!
# The hiding single-proof verifier under the log-strict and the ideal challenger

The transcript of the hiding single-proof verifier `Stark.verifyTensorMultiArityZk` (multi-stark's
`verify_multiple_claims` under `v6-zk`, the domain `multi-stark/v6-zk/transcript/single`) is that of
one shard of the hiding batch verifier (`P3/UnpinnedWalkZk.lean`) with two differences: the first
message is `firstMessage sys proof claims` (`Stark.singleHeaderMessage` of the header the proof and
its claims describe) instead of `batchFirstMessage`, and round `2` absorbs no shard index.

| round | message | samples |
|---|---|---|
| `0` | `firstMessage sys proof claims` | `β` |
| `1` | `[ext β]` | `γ` |
| `2` | `[ext γ] ++ secondMessage proof` | `α` |
| `3` | `[digest quotientCommit]` | `ζ` |
| `4` | the claimed values of `openingClaimsZk` | `kCol + kOpen` extension elements |
| `5 + r`, `r < R` | `[digest commit_r]`, then the witness if `commitPowBits ≠ 0` | a word if `commitPowBits ≠ 0`, the folding challenge |
| `5 + R` | `finalMessageMulti arities finalPoly`, then the witness if `queryPowBits ≠ 0` | a word if `queryPowBits ≠ 0`, `numQueries` words |

The samples are those of the batch (`schedAtZ`); the opening shape is the hiding shape of the
header decoded from round `0` (`histShapeS`). A message has at most two digests (the fixed-trace
and the stage-1 commitments in round `0`).

## Main results

* `zkSingleGrammar P key sys`, with the three facts the coupling reads (`zkSingleGrammar_props`);
  the bytes of the first message determine the header (`singleHeaderMessage_bytes_injective`);
* `roundOKS_chain`: the grammar parses every round of the chain of the proof (`shardChainS`);
* `singleZ_joint`, `zk_walk_single`: **the hiding single-proof verifier that accepts with the
  log-strict challenger of a log whose rounds carry the challenges of `f` accepts with the ideal
  challenger of `f`**, for any commitment schemes, for every proof and claims within the size
  bounds.
-/

namespace Cryptix.CertiFRI.P3.UnpinnedWalkZkSingle

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Fri Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling
open ByteTranscript PinnedWalk PinnedWalkMulti UnpinnedWalk UnpinnedWalkZk Cryptix.CertiFRI.P3.Wire

/-! ## The bytes of the first message -/

section Bytes

/-- The first message of the single-proof verifier, as a right-nested append. -/
theorem singleHeaderMessage_eq' (sys : System Goldilocks Digest)
    (h : ShardHeader Goldilocks Digest) :
    (singleHeaderMessage sys h : RawMsg) = shapeMessage sys ++ (activeMessage h.active ++
      (fixedMessage sys ++ (.digest h.stage1Commit :: (h.logDegrees.toList.map observeNat ++
        (claimsMessage h.claims ++ []))))) := by
  simp only [singleHeaderMessage, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil]

variable {N : ℕ} (hNp : N < Goldilocks.order)
include hNp

/-- **The bytes of the first message of the single-proof verifier determine the header**, within
the size bounds. -/
theorem singleHeaderMessage_bytes_injective {sys : System Goldilocks Digest} {B : Bounds}
    (hN : BoundsLE sys B N) {h h' : ShardHeader Goldilocks Digest} (hh : HeaderOk sys B h)
    (hh' : HeaderOk sys B h')
    (heq : obs3ListBytes (singleHeaderMessage sys h : RawMsg) =
      obs3ListBytes (singleHeaderMessage sys h' : RawMsg)) : h = h' := by
  have e : obs3ListBytes (singleHeaderMessage sys h : RawMsg) ++ ByteArray.empty =
      obs3ListBytes (singleHeaderMessage sys h' : RawMsg) ++ ByteArray.empty := by
    rw [heq]
  rw [singleHeaderMessage_eq', singleHeaderMessage_eq'] at e
  obtain ⟨-, e⟩ := bytes_append_inj rfl e
  simp only [activeMessage] at e
  obtain ⟨ha, e⟩ := map_append_inj (valid := fun _ => True) (κ := 0) (fun _ => rfl)
    (fun _ _ _ _ hb => bit_inj_exec goldilocksBase_refines_fp3 hb) (l := h.active.toList)
    (l' := h'.active.toList)
    (by rw [Array.length_toList, Array.length_toList, hh.active, hh'.active])
    (fun _ _ => trivial) (fun _ _ => trivial) e
  obtain ⟨-, e⟩ := bytes_append_inj rfl e
  obtain ⟨hd, e⟩ := bytes_cons_inj e rfl
  have hact : h.active = h'.active := Array.toList_inj.mp ha
  have hlen : h.logDegrees.toList.length = h'.logDegrees.toList.length := by
    rw [Array.length_toList, Array.length_toList, hh.logDegrees, hh'.logDegrees, hact]
  have hle : ∀ {g : ShardHeader Goldilocks Digest}, HeaderOk sys B g →
      ∀ x ∈ g.logDegrees.toList, x ≤ N := by
    intro g hg x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := hg.logDegree_le i
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi),
      Option.getD_some] at this
    rw [Array.getElem_toList]
    exact this.trans hN.logDegree
  obtain ⟨hl, e⟩ := map_append_inj (valid := fun x => x ≤ N) (κ := 0) (f := observeNat)
    (fun _ => rfl) (fun _ _ ha hb => observeNat_inj_goldilocks hNp ha hb) hlen (hle hh) (hle hh') e
  obtain ⟨hc, -⟩ := bpd_claims hNp h.claims h'.claims
    ⟨hh.claims.trans hN.claims, fun c hc => (hh.claim_len c hc).trans hN.len⟩
    ⟨hh'.claims.trans hN.claims, fun c hc => (hh'.claim_len c hc).trans hN.len⟩ [] [] _ _ e
  cases h
  cases h'
  simp only [ShardHeader.mk.injEq]
  exact ⟨hact, Observation.digest.inj hd, Array.toList_inj.mp hl, hc⟩

end Bytes

/-! ## The grammar -/

section Grammar

variable (P : Profile) (key : ZkKey) (sys : System Goldilocks Digest)

/-- The header a first message of the single-proof verifier encodes, if it encodes one within the
size bounds of the profile. -/
noncomputable def decodeHdrS (m0 : RawMsg) : Option (ShardHeader Goldilocks Digest) :=
  decodeBy (singleHeaderMessage (EF := GoldilocksExt3) sys) (HeaderOk sys P.bounds.toBounds) m0

/-- The hiding opening shape of the proof whose chain begins with the rounds `hist`: the hiding
shape of the header round `0` encodes. -/
noncomputable def histShapeS (hist : List RawMsg) : ClaimShape :=
  match decodeHdrS P sys (hist.getD 0 []) with
  | none => []
  | some h => hidingShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      key.hidingParams h.active h.logDegrees

/-- The kinds of the message of round `j ≥ 1` of a hiding single proof with opening shape
`shape`: those of a hiding shard (`KindsAtZ`), except round `2`, which carries no shard index. -/
def KindsAtS (params : FriParams) (shape : ClaimShape) : ℕ → List (Fin 3) → Prop
  | 0, _ => False
  | 1, ks => ks = [1]
  | 2, ks => ∃ n, ks = 1 :: 2 :: List.replicate n 1
  | 3, ks => ks = [2]
  | 4, ks => ks ≠ [] ∧ ks = List.replicate ks.length 1
  | j + 5, ks => KindsAtM params shape (j + 6) ks

/-- The messages the grammar admits after the rounds `hist`. -/
def ValidS (hist : List RawMsg) (m : RawMsg) : Prop :=
  if hist.length = 0 then
    ∃ h, HeaderOk sys P.bounds.toBounds h ∧ m = singleHeaderMessage sys h
  else KindsAtS sys.fri (histShapeS P key sys hist) hist.length (m.map obs3Kind)

open Classical in
/-- **The grammar of the hiding single-proof verifier.** -/
noncomputable def zkSingleGrammar : Grammar where
  initBytes := (v6ZkSingleInit key).input
  parse hist bytes :=
    if h : ∃ m, ValidS P key sys hist m ∧ obs3ListBytes m = bytes then some (Classical.choose h)
    else none
  sched L := match L.length with
    | 0 => []
    | j + 1 => schedAtZ sys.fri (histShapeS P key sys L) j
  maxDigests := 2

theorem zkSingleGrammar_maxDigests : (zkSingleGrammar P key sys).maxDigests = 2 :=
  rfl

theorem zkSingleGrammar_initBytes_size : 32 ≤ (zkSingleGrammar P key sys).initBytes.size := by
  show 32 ≤ (v6ZkSingleInit key).input.size
  rw [v6ZkSingleInit_eq]
  exact zkGrammar_initBytes_size P key sys

theorem zkSingleGrammar_sched (ms : ℕ → RawMsg) (i : ℕ) :
    (zkSingleGrammar P key sys).sched (histOf ms (i + 1)) =
      schedAtZ sys.fri (histShapeS P key sys (histOf ms (i + 1))) i := by
  show (match (histOf ms (i + 1)).length with
    | 0 => []
    | j + 1 => schedAtZ sys.fri (histShapeS P key sys (histOf ms (i + 1))) j) = _
  rw [length_histOf]

theorem kindsAtS_unique {params : FriParams} {shape : ClaimShape} {j : ℕ} {ks ks' : List (Fin 3)}
    (h : KindsAtS params shape j ks) (h' : KindsAtS params shape j ks')
    (hw : kindsWidth ks = kindsWidth ks') : ks = ks' := by
  rcases j with _ | _ | _ | _ | _ | j
  · exact h.elim
  · simp only [KindsAtS] at h h'
    rw [h, h']
  · simp only [KindsAtS] at h h'
    obtain ⟨n, rfl⟩ := h
    obtain ⟨n', rfl⟩ := h'
    simp only [kindsWidth_cons, kindsWidth_replicate, kindWidth_one, kindWidth_two] at hw
    have : n = n' := by omega
    rw [this]
  · simp only [KindsAtS] at h h'
    rw [h, h']
  · simp only [KindsAtS] at h h'
    replace h := h.2
    replace h' := h'.2
    have hl : ks.length = ks'.length := by
      rw [h, h'] at hw
      simp only [kindsWidth_replicate, kindWidth_one] at hw
      omega
    rw [h, h', hl]
  · exact kindsAtM_unique (j := j + 6) h h' hw

theorem kindsAtS_nil {params : FriParams} {shape : ClaimShape} :
    ∀ j, ¬ KindsAtS params shape j []
  | 0, h => h
  | 1, h => by cases h
  | 2, h => by obtain ⟨n, hn⟩ := h; cases hn
  | 3, h => by cases h
  | 4, h => h.1 rfl
  | j + 5, h => kindsAtM_nil (j + 6) h

variable {P sys}

/-- **The admitted messages are determined by their bytes.** -/
theorem validS_unique {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N) (hNp : N < Goldilocks.order)
    {hist : List RawMsg} {m m' : RawMsg} (h : ValidS P key sys hist m)
    (h' : ValidS P key sys hist m') (e : obs3ListBytes m = obs3ListBytes m') : m = m' := by
  unfold ValidS at h h'
  split_ifs at h h' with h0
  · obtain ⟨hd, hhd, rfl⟩ := h
    obtain ⟨hd', hhd', rfl⟩ := h'
    rw [singleHeaderMessage_bytes_injective hNp hN hhd hhd' e]
  · have hk := kindsAtS_unique h h' (by rw [← size_obs3ListBytes, ← size_obs3ListBytes, e])
    exact obs3ListBytes_injective hk e

open Classical in
theorem zkSingleGrammar_parse {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {hist : List RawMsg} {m : RawMsg} (h : ValidS P key sys hist m) :
    (zkSingleGrammar P key sys).parse hist (obs3ListBytes m) = some m := by
  show (if h : ∃ m', ValidS P key sys hist m' ∧ obs3ListBytes m' = obs3ListBytes m then
    some (Classical.choose h) else none) = some m
  split
  · next hex =>
    exact congrArg some (validS_unique key hN hNp (Classical.choose_spec hex).1 h
      (Classical.choose_spec hex).2)
  · next hex => exact absurd ⟨m, h, rfl⟩ hex

open Classical in
theorem zkSingleGrammar_parse_spec {hist : List RawMsg} {b : ByteArray} {m : RawMsg}
    (h : (zkSingleGrammar P key sys).parse hist b = some m) :
    ValidS P key sys hist m ∧ obs3ListBytes m = b := by
  change (if h : ∃ m', ValidS P key sys hist m' ∧ obs3ListBytes m' = b then
    some (Classical.choose h) else none) = some m at h
  split at h
  · next hex =>
    cases h
    exact Classical.choose_spec hex
  · cases h

variable (P sys) in
/-- The properties of the grammar the coupling of the transcript simulator reads. -/
theorem zkSingleGrammar_props :
    32 ≤ (zkSingleGrammar P key sys).initBytes.size ∧
      (∀ hist b b' m, (zkSingleGrammar P key sys).parse hist b = some m →
        (zkSingleGrammar P key sys).parse hist b' = some m → b = b') ∧
      ∀ hist, hist ≠ [] → (zkSingleGrammar P key sys).parse hist ByteArray.empty = none := by
  refine ⟨zkSingleGrammar_initBytes_size P key sys, fun hist b b' m h h' =>
    (zkSingleGrammar_parse_spec key h).2.symm.trans (zkSingleGrammar_parse_spec key h').2,
    fun hist hne => ?_⟩
  cases hp : (zkSingleGrammar P key sys).parse hist ByteArray.empty with
  | none => rfl
  | some m =>
    exfalso
    obtain ⟨hv, hb⟩ := zkSingleGrammar_parse_spec key hp
    obtain rfl := eq_nil_of_obs3ListBytes_empty hb
    have hl : hist.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.mp h0)
    unfold ValidS at hv
    simp only [hl, ↓reduceIte, List.map_nil] at hv
    exact kindsAtS_nil _ hv

end Grammar

/-! ## The chain of a single proof -/

section Chain

/-- **The chain of a hiding single proof**: the rounds of `shardChainZ` with no shard index in
round `2`. -/
def shardChainS (m0 : RawMsg) (β γ : GoldilocksExt3) {IP CP : Type}
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) (params : FriParams) :
    ℕ → RawMsg
  | 0 => m0
  | 1 => [.ext β]
  | 2 => .ext γ :: secondMessage proof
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

theorem kinds_secondMessage_single {IP CP : Type} (γ : GoldilocksExt3)
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP) :
    ((.ext γ :: secondMessage proof : RawMsg).map obs3Kind) =
      1 :: 2 :: List.replicate proof.intermediateAccumulators.size 1 := by
  rw [List.map_cons, secondMessage_kinds]
  rfl

/-- The first message of the single-proof verifier has at most two digests: the fixed-trace and
the stage-1 commitments. -/
theorem length_digestsIn_firstMessage_le (sys : System Goldilocks Digest) {IP CP : Type}
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP) (claims : Array (Array Goldilocks)) :
    (digestsIn (firstMessage sys proof claims : RawMsg)).length ≤ 2 := by
  rw [digestsIn_firstMessage_eq]
  cases sys.preprocessedCommit with
  | none => simp
  | some _ => simp

variable {P : Profile} {sys : System Goldilocks Digest} (key : ZkKey)
  (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
  (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
include hN hNp

theorem decodeHdrS_single {hdr : ShardHeader Goldilocks Digest}
    (hhdr : HeaderOk sys P.bounds.toBounds hdr) :
    decodeHdrS P sys (singleHeaderMessage sys hdr) = some hdr :=
  decodeBy_enc (enc := singleHeaderMessage (EF := GoldilocksExt3) sys)
    (fun _ _ ha ha' e => singleHeaderMessage_injective goldilocksBase_refines_fp3 hN
      (Fp3Model.natCast_inj_le hNp) ha ha' e) hhdr

theorem histShapeS_chain {IP CP : Type} {proof : Proof Goldilocks GoldilocksExt3 Digest IP CP}
    {claims : Array (Array Goldilocks)}
    (hhdr : HeaderOk sys P.bounds.toBounds ⟨proof.active, proof.stage1Commit, proof.logDegrees,
      claims⟩)
    {ms : ℕ → RawMsg} (h0 : ms 0 = firstMessage sys proof claims) {n : ℕ} (hn : 1 ≤ n) :
    histShapeS P key sys (histOf ms n) =
      hidingShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        key.hidingParams proof.active proof.logDegrees := by
  have hg : (histOf ms n).getD 0 [] = ms 0 := by
    rw [histOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show 0 < n by omega)]
    rfl
  have hdec : decodeHdrS P sys ((histOf ms n).getD 0 []) =
      some ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ := by
    rw [hg, h0, firstMessage_eq]
    exact decodeHdrS_single hN hNp hhdr
  unfold histShapeS
  rw [hdec]

theorem schedS_chain {IP CP : Type} {proof : Proof Goldilocks GoldilocksExt3 Digest IP CP}
    {claims : Array (Array Goldilocks)}
    (hhdr : HeaderOk sys P.bounds.toBounds ⟨proof.active, proof.stage1Commit, proof.logDegrees,
      claims⟩)
    {ms : ℕ → RawMsg} (h0 : ms 0 = firstMessage sys proof claims) {shape : ClaimShape}
    (hshape : shape = hidingShape sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) key.hidingParams proof.active proof.logDegrees) (i : ℕ) :
    (zkSingleGrammar P key sys).sched (histOf ms (i + 1)) = schedAtZ sys.fri shape i := by
  rw [zkSingleGrammar_sched]
  rcases i with _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [histShapeS_chain key hN hNp hhdr h0 (by omega), hshape]

theorem roundOKS_chain {IP CP : Type} (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    {claims : Array (Array Goldilocks)}
    (hhdr : HeaderOk sys P.bounds.toBounds ⟨proof.active, proof.stage1Commit, proof.logDegrees,
      claims⟩)
    {β γ : GoldilocksExt3} {oclaims : Array (CommitmentOpening GoldilocksExt3 Digest)}
    (hshape : claimShape oclaims = hidingShape sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) key.hidingParams proof.active proof.logDegrees)
    (hvne : (claimValues oclaims).toList ≠ []) (hfne : proof.openingProof.finalPoly.size ≠ 0)
    (i : ℕ) (hi : i ≤ roundsM sys.fri (claimShape oclaims) + 5) :
    RoundOK (zkSingleGrammar P key sys)
      (shardChainS (firstMessage sys proof claims) β γ proof oclaims sys.fri) i := by
  set ms := shardChainS (firstMessage sys proof claims) β γ proof oclaims sys.fri with hms
  have hval : ValidS P key sys (histOf ms i) (ms i) := by
    unfold ValidS
    rw [length_histOf]
    rcases i with _ | i
    · simp only [↓reduceIte]
      exact ⟨_, hhdr, rfl⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rcases i with _ | _ | _ | _ | j
    · rfl
    · exact ⟨proof.intermediateAccumulators.size, kinds_secondMessage_single γ proof⟩
    · rfl
    · exact ⟨fun h => hvne (List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp h)), kinds_map_ext _⟩
    · rw [histShapeS_chain key hN hNp hhdr rfl (by omega), ← hshape]
      show KindsAtM sys.fri (claimShape oclaims) (j + 6) ((ms (j + 5)).map obs3Kind)
      simp only [KindsAtM, ms, shardChainS]
      by_cases hj : j < roundsM sys.fri (claimShape oclaims)
      · simp only [hj, ↓reduceIte, List.map_cons]
        split <;> rfl
      · have hj' : j = roundsM sys.fri (claimShape oclaims) := by omega
        simp only [hj, ↓reduceIte]
        refine ⟨hj', ?_, proof.openingProof.finalPoly.size, ?_⟩
        · intro h
          have hl := congrArg List.length h
          simp only [List.map_append, List.length_append, List.length_map, finalMessageMulti,
            Array.length_toList, List.length_nil] at hl
          omega
        rw [List.map_append, finalMessageMulti_kinds]
        split <;> rfl
  refine ⟨zkSingleGrammar_parse key hN hNp hval, ?_⟩
  rw [length_digestsIn, zkSingleGrammar_maxDigests]
  unfold ValidS at hval
  rw [length_histOf] at hval
  have hc1 : ∀ n, (List.replicate n (1 : Fin 3)).count 2 = 0 := fun n =>
    List.count_eq_zero.mpr fun h => by simp [List.mem_replicate] at h
  have hc0 : ∀ n, (List.replicate n (0 : Fin 3)).count 2 = 0 := fun n =>
    List.count_eq_zero.mpr fun h => by simp [List.mem_replicate] at h
  rcases i with _ | _ | _ | _ | _ | j
  · rw [← length_digestsIn]
    exact length_digestsIn_firstMessage_le sys proof claims
  all_goals simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hval
  · rw [hval]; simp
  · obtain ⟨n, hn⟩ := hval
    rw [hn]; simp [hc1]
  · rw [hval]; simp
  · rw [hval.2, hc1]; omega
  · rw [histShapeS_chain key hN hNp hhdr rfl (by omega), ← hshape] at hval
    change KindsAtM sys.fri (claimShape oclaims) (j + 6) _ at hval
    simp only [KindsAtM] at hval
    by_cases hj : j < roundsM sys.fri (claimShape oclaims)
    · simp only [hj, ↓reduceIte] at hval
      rw [hval]; split <;> simp
    · simp only [hj, ↓reduceIte] at hval
      obtain ⟨-, -, a, ha⟩ := hval
      rw [ha]; split <;> simp [hc1, hc0]

end Chain

/-! ## The single proof -/

section Single

variable {P : Profile} {key : ZkKey} {sys : System Goldilocks Digest} {l : Log ByteAns}
  {fslots slots : ℕ} {s₀ : Digest} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}

theorem finalPoly_ne_of_checkAfterChallengesTensorMultiArityZk {σ : Type}
    {iM : Mmcs Goldilocks Digest} {fM : Mmcs GoldilocksExt3 Digest}
    {C : Challenger σ Goldilocks GoldilocksExt3 Digest} {sys : System Goldilocks Digest} {s : σ}
    {β γ acc : GoldilocksExt3}
    {proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof}
    (h : checkAfterChallengesTensorMultiArityZk iM fM C sys proof s β γ acc = true) :
    proof.openingProof.finalPoly.size ≠ 0 := by
  unfold checkAfterChallengesTensorMultiArityZk at h
  simp only [Bool.and_eq_true, verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule] at h
  exact finalPoly_ne_of_shapeOkMultiArity h.1.2.2.1

/-- **The check of a hiding single proof**: from the states related after `γ`, the check after
the lookup challenges that accepts with the log-strict challenger accepts with the ideal
challenger. -/
theorem singleZ_joint (hc : CouplingFacts .v6ZkSingle l (zkSingleGrammar P key sys) s₀ f)
    (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    {claims : Array (Array Goldilocks)}
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hhdr : HeaderOk sys P.bounds.toBounds ⟨proof.active, proof.stage1Commit, proof.logDegrees,
      claims⟩)
    (hshape : shapeOkZk key.hidingParams sys proof = true)
    {β γ acc : GoldilocksExt3}
    {ms0 : ℕ → RawMsg} (h0 : ms0 0 = firstMessage sys proof claims) (h1 : ms0 1 = [.ext β])
    {s : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (hA : RA .v6ZkSingle l (zkSingleGrammar P key sys) ms0 2 [.ext γ] s t)
    (h : checkAfterChallengesTensorMultiArityZk iM fM (strictLog .v6ZkSingle l) sys proof
      (some s) β γ acc = true) :
    checkAfterChallengesTensorMultiArityZk iM fM (idealChal s₀ f) sys proof t β γ acc = true := by
  have hNA := noneAbsorbing_strictLog .v6ZkSingle l
  have hf0 : 0 < fslots := by omega
  have hs0 : 0 < slots := by omega
  have hfne := finalPoly_ne_of_checkAfterChallengesTensorMultiArityZk h
  cases hst : (mainChallenges (strictLog .v6ZkSingle l) (some s) proof).state with
  | none =>
    rw [checkAfterChallengesTensorMultiArityZk_of_none hNA _ _ sys proof _ β γ acc hst] at h
    exact absurd h Bool.false_ne_true
  | some sζ =>
  set ζ := (mainChallenges (strictLog .v6ZkSingle l) (some s) proof).zeta with hζ
  set oclaims := openingClaimsZk sys proof ζ with hclaims
  set ms := shardChainS (firstMessage sys proof claims) β γ proof oclaims sys.fri with hms
  have hshapeC : claimShape oclaims = hidingShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) key.hidingParams proof.active
        proof.logDegrees := by
    rw [hclaims, claimShape_openingClaimsZk key.hidingParams sys proof hshape ζ]
  have hok := roundOKS_chain key hN hNp proof hhdr (β := β) (γ := γ) hshapeC
    (claimValues_openingClaimsZk_ne_nil key.hidingParams sys proof hshape ζ) hfne
  have hsch := schedS_chain key hN hNp hhdr (ms := ms) rfl hshapeC
  have hA' : RA .v6ZkSingle l (zkSingleGrammar P key sys) ms 2 [.ext γ] s t := by
    refine hA.congr fun j hj => ?_
    rcases j with _ | _ | j
    · exact h0
    · exact h1
    · omega
  obtain ⟨hα, hζ', hS4⟩ := mainChallenges_joint s₀ f hc hf0 proof hA' rfl rfl
    (hok 2 (by omega)) (hok 3 (by omega)) (hsch 2) (hsch 3) hst
  unfold checkAfterChallengesTensorMultiArityZk at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rw [hst] at h
  rw [← hα, ← hζ']
  obtain ⟨⟨⟨hz, htc⟩, hvc⟩, hco⟩ := h
  refine ⟨⟨⟨hz, htc⟩, ?_⟩, hco⟩
  have htc' := htc
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at htc'
  have hW := (shapeZkFacts_of_shapeOkZk hshape).randomizerWidth
  have hR : ∀ r, 3 + 1 + r + 1 = r + 5 := fun r => by omega
  refine verifyClaimsFromTensorMultiArity_joint s₀ f hc hf0 hs0 _ _ sys.fri oclaims
    proof.openingProof (j := 3) (by rw [hsch 3]; exact hS4)
    (by rw [hsch 3]; exact List.cons_ne_nil _ _)
    rfl (claimValues_openingClaimsZk_ne_nil key.hidingParams sys proof hshape ζ)
    (hsch 4) (hok 4 (by omega)) ((ByteQueries.tensor_le_of_tensorCapOk htc).trans hfslots)
    (by
      rw [hshapeC]
      exact pos_tensorChallenges_hidingShape sys _ _ hW _ _)
    (fun r hr => ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ (by omega) (lt_of_le_of_lt htc'.1 (by norm_num)) hvc
  · rw [hR r]
    simp only [hms, shardChainS, hr, ↓reduceIte]
  · rw [hR r, hsch (r + 5)]
    simp only [schedAtZ, schedAtM, hr, ↓reduceIte]
  · rw [hR r]
    exact hok (r + 5) (by omega)
  · rw [hR]
    simp only [hms, shardChainS, lt_irrefl, ↓reduceIte]
  · rw [hR, hsch]
    simp only [schedAtZ, schedAtM, lt_irrefl, ↓reduceIte]
  · rw [hR]
    exact hok _ le_rfl

end Single

/-! ## The verdict -/

section Verdict

variable {σ σ' : Type}

/-- The lookup challenges of the single-proof verifier and the state after them. -/
def lcOfS (C : Challenger σ Goldilocks GoldilocksExt3 Digest) (init : σ)
    (sys : System Goldilocks Digest) {IP CP : Type} (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP) :
    GoldilocksExt3 × GoldilocksExt3 × σ :=
  lookupChallenges C (C.observeAll init (firstMessage sys proof claims))

/-- The hiding single-proof verifier, as its parts. -/
theorem verifyTensorMultiArityZk_eq (hp : HidingParams) (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (init : σ) (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    verifyTensorMultiArityZk hp iM fM C init sys claims proof =
      ((shapeOkZk hp sys proof && residual proof == 0) &&
        ((claimsAccumulator (lcOfS C init sys claims proof).1
            (lcOfS C init sys claims proof).2.1 claims).1 &&
          checkAfterChallengesTensorMultiArityZk iM fM C sys proof
            (lcOfS C init sys claims proof).2.2 (lcOfS C init sys claims proof).1
            (lcOfS C init sys claims proof).2.1
            (claimsAccumulator (lcOfS C init sys claims proof).1
              (lcOfS C init sys claims proof).2.1 claims).2)) :=
  rfl

/-- **The verdict of the hiding single-proof verifier reads the challenger through `β`, `γ` and
the check after them.** -/
theorem verifyTensorMultiArityZk_of_joint (hp : HidingParams) (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest)
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (C' : Challenger σ' Goldilocks GoldilocksExt3 Digest) (init : σ) (init' : σ')
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hb : (lcOfS C' init' sys claims proof).1 = (lcOfS C init sys claims proof).1)
    (hg : (lcOfS C' init' sys claims proof).2.1 = (lcOfS C init sys claims proof).2.1)
    (hsh : checkAfterChallengesTensorMultiArityZk iM fM C sys proof
        (lcOfS C init sys claims proof).2.2 (lcOfS C init sys claims proof).1
        (lcOfS C init sys claims proof).2.1
        (claimsAccumulator (lcOfS C init sys claims proof).1
          (lcOfS C init sys claims proof).2.1 claims).2 = true →
      checkAfterChallengesTensorMultiArityZk iM fM C' sys proof
        (lcOfS C' init' sys claims proof).2.2 (lcOfS C init sys claims proof).1
        (lcOfS C init sys claims proof).2.1
        (claimsAccumulator (lcOfS C init sys claims proof).1
          (lcOfS C init sys claims proof).2.1 claims).2 = true)
    (h : verifyTensorMultiArityZk hp iM fM C init sys claims proof = true) :
    verifyTensorMultiArityZk hp iM fM C' init' sys claims proof = true := by
  rw [verifyTensorMultiArityZk_eq] at h ⊢
  rw [hb, hg]
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨hpre, hacc, hcheck⟩ := h
  exact ⟨hpre, hacc, hsh hcheck⟩

/-- A `none` after the lookup challenges makes the hiding single-proof verifier reject. -/
theorem verifyTensorMultiArityZk_of_lookup_none {C : Challenger (Option σ) Goldilocks
    GoldilocksExt3 Digest} (hC : NoneAbsorbing C) (hp : HidingParams)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest) (init : Option σ)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (lcOfS C init sys claims proof).2.2 = none) :
    verifyTensorMultiArityZk hp iM fM C init sys claims proof = false := by
  rw [verifyTensorMultiArityZk_eq, hfail,
    checkAfterChallengesTensorMultiArityZk_of_none hC iM fM sys proof none _ _ _
      (hC.mainChallenges_none proof)]
  simp

end Verdict

/-! ## The walk -/

section Walk

theorem v6ZkSingleInit_eq_absorbing (key : ZkKey) :
    v6ZkSingleInit key = absorbing (v6ZkSingleInit key).input := by
  rw [v6ZkSingleInit_eq]
  exact v6ZkBatchInit_eq_absorbing key

/-- **The walk of the hiding single-proof verifier.** The hiding single-proof verifier that
accepts, with the log-strict challenger of a log whose rounds carry the challenges of `f`, a proof
and claims within the size bounds of the profile accepts them with the ideal challenger of `f`,
for any commitment schemes. -/
theorem zk_walk_single {P : Profile} {key : ZkKey} {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6ZkSingle l (zkSingleGrammar P key sys) s₀ f)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hcov : Admissible.preambleCoveredOk P.bounds
      ⟨#[⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩], #[]⟩ = true)
    (hstrict : verifyTensorMultiArityZk key.hidingParams iM fM
      (strictLog .v6ZkSingle l) (some (v6ZkSingleInit key)) sys claims proof = true) :
    verifyTensorMultiArityZk key.hidingParams iM fM
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys claims proof = true := by
  have hNA := noneAbsorbing_strictLog .v6ZkSingle l
  have hN := boundsLE_boundsMax sys P.bounds
  obtain ⟨-, hhdrs, -, -⟩ := Admissible.preambleCoveredOk_spec hcov
  have hcl := hhdrs ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩
    (Array.mem_toList_iff.mp (List.mem_singleton.mpr rfl))
  set m0 : RawMsg := firstMessage sys proof claims
  rcases hlc : lookupChallenges (strictLog .v6ZkSingle l)
      ((strictLog .v6ZkSingle l).observeAll (some (v6ZkSingleInit key)) m0) with
    ⟨β, γ, _ | sγ⟩
  · exfalso
    have hlc0 : lcOfS (strictLog .v6ZkSingle l) (some (v6ZkSingleInit key)) sys claims proof =
        (β, γ, none) := hlc
    have := verifyTensorMultiArityZk_of_lookup_none hNA key.hidingParams iM fM
      (some (v6ZkSingleInit key)) sys claims proof (by rw [hlc0])
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  have hlc0 : lcOfS (strictLog .v6ZkSingle l) (some (v6ZkSingleInit key)) sys claims proof =
      (β, γ, some sγ) := hlc
  have hs := hstrict
  rw [verifyTensorMultiArityZk_eq, hlc0] at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨hshape, -⟩, -, -⟩ := hs
  have hhdr : HeaderOk sys P.bounds.toBounds
      ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ :=
    headerOk_of_shapeOkZk sys key.hidingParams P.bounds.toBounds hshape rfl rfl hcl.1 hcl.2
  have hinit := v6ZkSingleInit_eq_absorbing key
  rw [hinit] at hlc
  set oclaims0 := openingClaimsZk sys proof 0
  have hshape0 : claimShape oclaims0 = hidingShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) key.hidingParams
      proof.active proof.logDegrees :=
    claimShape_openingClaimsZk key.hidingParams sys proof hshape 0
  have hfne : proof.openingProof.finalPoly.size ≠ 0 := by
    have hs' := hstrict
    rw [verifyTensorMultiArityZk_eq, hlc0] at hs'
    simp only [Bool.and_eq_true] at hs'
    exact finalPoly_ne_of_checkAfterChallengesTensorMultiArityZk hs'.2.2
  have hok0 := roundOKS_chain key hN hNp proof hhdr (β := β) (γ := γ) hshape0
    (claimValues_openingClaimsZk_ne_nil key.hidingParams sys proof hshape 0) hfne
  have hsch0 := schedS_chain key hN hNp hhdr
    (ms := shardChainS m0 β γ proof oclaims0 sys.fri) rfl hshape0
  obtain ⟨hβI, hγI, hA⟩ := prefixU_joint (G := zkSingleGrammar P key sys)
    (ms := shardChainS m0 β γ proof oclaims0 sys.fri) s₀ f hc (by omega)
    (hok0 0 (by omega)) (hok0 1 (by omega)) (hsch0 0) (hsch0 1) hlc rfl
  have hβI' : (lcOfS (idealChal s₀ f) UStateTensor.init sys claims proof).1 = β := hβI
  have hγI' : (lcOfS (idealChal s₀ f) UStateTensor.init sys claims proof).2.1 = γ := hγI
  have hA' : RA .v6ZkSingle l (zkSingleGrammar P key sys)
      (shardChainS m0 β γ proof oclaims0 sys.fri)
      2 [.ext γ] sγ (lcOfS (idealChal s₀ f) UStateTensor.init sys claims proof).2.2 := hA
  refine verifyTensorMultiArityZk_of_joint key.hidingParams iM fM
    (strictLog .v6ZkSingle l) (idealChal s₀ f) (some (v6ZkSingleInit key)) UStateTensor.init sys
    claims proof (by rw [hlc0, hβI']) (by rw [hlc0, hγI']) ?_ hstrict
  intro hsx
  rw [hlc0] at hsx ⊢
  exact singleZ_joint hc hN hNp hfslots hslots iM fM proof hhdr hshape rfl rfl hA' hsx

end Walk

end Cryptix.CertiFRI.P3.UnpinnedWalkZkSingle
