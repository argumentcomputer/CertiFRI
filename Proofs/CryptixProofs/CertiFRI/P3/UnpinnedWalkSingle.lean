import CryptixProofs.CertiFRI.P3.UnpinnedWalkMulti
import CryptixProofs.CertiFRI.P3.CompactOracle
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# The transparent single-proof verifier under the log-strict and the ideal challenger

The transcript of the single-proof verifier `Stark.verifyTensorMultiArity` (multi-stark's
`verify_multiple_claims`, the domain `multi-stark/v6/transcript/single`) is that of the one shard
of the variable-arity batch verifier (`P3/UnpinnedWalkMulti.lean`) with two differences: the first
message is `firstMessage sys proof claims` (`Stark.singleHeaderMessage` of the header the proof
and its claims describe) instead of `batchFirstMessage`, and round `2` absorbs no shard index.

| round | message | samples |
|---|---|---|
| `0` | `firstMessage sys proof claims` | `β` |
| `1` | `[ext β]` | `γ` |
| `2` | `[ext γ] ++ secondMessage proof` | `α` |
| `3` | `[digest quotientCommit]` | `ζ` |
| `4` | the claimed values of `openingClaims` | `kCol + kOpen` extension elements |
| `5 + r`, `r < R` | `[digest commit_r]`, then the witness if `commitPowBits ≠ 0` | a word if `commitPowBits ≠ 0`, the folding challenge |
| `5 + R` | `finalMessageMulti arities finalPoly`, then the witness if `queryPowBits ≠ 0` | a word if `queryPowBits ≠ 0`, `numQueries` words |

The samples are those of the batch (`UnpinnedWalk.schedAtU multiTail`); the opening shape is the
shape of the header decoded from round `0` (`histShapeS`). A message has at most two digests (the
fixed-trace and the stage-1 commitments in round `0`).

## Main results

* `singleGrammar P key sys`, with the three facts the coupling reads (`singleGrammar_props`); the
  bytes of the first message determine the header (`singleHeaderMessage_bytes_injective`);
* `roundOKS_chain`: the grammar parses every round of the chain of the proof (`shardChainS`);
* `singleS_joint`, `single_walk`: **the single-proof verifier that accepts with the log-strict
  challenger of a log whose rounds carry the challenges of `f` accepts with the ideal challenger of
  `f`**, for any commitment schemes, for every proof and claims within the size bounds.
* `singleGrammarFam`, `singleGrammarFam_agrees`, `singleGrammarFam_walk`: one grammar for the
  single-proof transcripts of all the systems `sys.withFixedCommit d`, which agrees with the
  grammar of every member, and the walk of every member from the coupling facts of the family
  grammar. The commitment is read from the first message after the sizes of the system and one
  activation bit per circuit (`commitOfS`).
-/

namespace Cryptix.CertiFRI.P3.UnpinnedWalkSingle

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Fri Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling
open ByteTranscript PinnedWalk PinnedWalkMulti PinnedWalkFamily UnpinnedWalk Cryptix.CertiFRI.P3.Wire

/-- The initial state of the single-proof challenger is that of the batch challenger: observing
does not hash. -/
theorem v6SingleInit_eq (key : Key) : v6SingleInit key = v6BatchInit key := by
  have hs : v6SingleInit key = [observeNat 3, observeNat 2, .digest key.vkDigest].foldl
      ChallengerState.observe3 (ChallengerState.new (v6Seed key.params)) := by
    show ([observeNat 3, observeNat 2, .digest key.vkDigest].foldl ChallengerState.observe3
      (ChallengerState.new (v6Seed key.params))) = _
    rfl
  have hb : v6BatchInit key = [observeNat 3, observeNat 2, .digest key.vkDigest].foldl
      ChallengerState.observe3 (ChallengerState.new (v6Seed key.params)) := by
    show ([observeNat 3, observeNat 2, .digest key.vkDigest].foldl ChallengerState.observe3
      (ChallengerState.new (v6Seed key.params))) = _
    rfl
  rw [hs, hb]

theorem v6SingleInit_exhausted (key : Key) : (v6SingleInit key).exhausted = false := by
  rw [v6SingleInit_eq]
  exact v6BatchInit_exhausted key

theorem v6SingleInit_eq_absorbing (key : Key) :
    v6SingleInit key = absorbing (v6SingleInit key).input := by
  rw [v6SingleInit_eq]
  exact v6BatchInit_eq_absorbing key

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

variable (P : Profile) (key : Key) (sys : System Goldilocks Digest)

/-- The header a first message of the single-proof verifier encodes, if it encodes one within the
size bounds of the profile. -/
noncomputable def decodeHdrS (m0 : RawMsg) : Option (ShardHeader Goldilocks Digest) :=
  decodeBy (singleHeaderMessage (EF := GoldilocksExt3) sys) (HeaderOk sys P.bounds.toBounds) m0

/-- The opening shape of the proof whose chain begins with the rounds `hist`: the shape of the
header round `0` encodes. -/
noncomputable def histShapeS (hist : List RawMsg) : ClaimShape :=
  match decodeHdrS P sys (hist.getD 0 []) with
  | none => []
  | some h => starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      h.active h.logDegrees

/-- The kinds of the message of round `j ≥ 1` of a single proof with opening shape `shape`: those
of a shard of the variable-arity batch verifier, except round `2`, which carries no shard index. -/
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
  else KindsAtS sys.fri (histShapeS P sys hist) hist.length (m.map obs3Kind)

open Classical in
/-- **The grammar of the single-proof verifier.** -/
noncomputable def singleGrammar : Grammar where
  initBytes := (v6SingleInit key).input
  parse hist bytes :=
    if h : ∃ m, ValidS P sys hist m ∧ obs3ListBytes m = bytes then some (Classical.choose h)
    else none
  sched L := match L.length with
    | 0 => []
    | j + 1 => schedAtU multiTail sys.fri (histShapeS P sys L) j
  maxDigests := 2

theorem singleGrammar_maxDigests : (singleGrammar P key sys).maxDigests = 2 :=
  rfl

theorem singleGrammar_initBytes_size : 32 ≤ (singleGrammar P key sys).initBytes.size := by
  show 32 ≤ (v6SingleInit key).input.size
  rw [v6SingleInit_eq]
  exact pinnedGrammar_initBytes_size P key sys

theorem singleGrammar_sched (ms : ℕ → RawMsg) (i : ℕ) :
    (singleGrammar P key sys).sched (histOf ms (i + 1)) =
      schedAtU multiTail sys.fri (histShapeS P sys (histOf ms (i + 1))) i := by
  show (match (histOf ms (i + 1)).length with
    | 0 => []
    | j + 1 => schedAtU multiTail sys.fri (histShapeS P sys (histOf ms (i + 1))) j) = _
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
    {hist : List RawMsg} {m m' : RawMsg} (h : ValidS P sys hist m)
    (h' : ValidS P sys hist m') (e : obs3ListBytes m = obs3ListBytes m') : m = m' := by
  unfold ValidS at h h'
  split_ifs at h h' with h0
  · obtain ⟨hd, hhd, rfl⟩ := h
    obtain ⟨hd', hhd', rfl⟩ := h'
    rw [singleHeaderMessage_bytes_injective hNp hN hhd hhd' e]
  · have hk := kindsAtS_unique h h' (by rw [← size_obs3ListBytes, ← size_obs3ListBytes, e])
    exact obs3ListBytes_injective hk e

open Classical in
theorem singleGrammar_parse {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {hist : List RawMsg} {m : RawMsg} (h : ValidS P sys hist m) :
    (singleGrammar P key sys).parse hist (obs3ListBytes m) = some m := by
  show (if h : ∃ m', ValidS P sys hist m' ∧ obs3ListBytes m' = obs3ListBytes m then
    some (Classical.choose h) else none) = some m
  split
  · next hex =>
    exact congrArg some (validS_unique hN hNp (Classical.choose_spec hex).1 h
      (Classical.choose_spec hex).2)
  · next hex => exact absurd ⟨m, h, rfl⟩ hex

open Classical in
theorem singleGrammar_parse_spec {hist : List RawMsg} {b : ByteArray} {m : RawMsg}
    (h : (singleGrammar P key sys).parse hist b = some m) :
    ValidS P sys hist m ∧ obs3ListBytes m = b := by
  change (if h : ∃ m', ValidS P sys hist m' ∧ obs3ListBytes m' = b then
    some (Classical.choose h) else none) = some m at h
  split at h
  · next hex =>
    cases h
    exact Classical.choose_spec hex
  · cases h

variable (P sys) in
/-- The properties of the grammar the coupling of the transcript simulator reads. -/
theorem singleGrammar_props :
    32 ≤ (singleGrammar P key sys).initBytes.size ∧
      (∀ hist b b' m, (singleGrammar P key sys).parse hist b = some m →
        (singleGrammar P key sys).parse hist b' = some m → b = b') ∧
      ∀ hist, hist ≠ [] → (singleGrammar P key sys).parse hist ByteArray.empty = none := by
  refine ⟨singleGrammar_initBytes_size P key sys, fun hist b b' m h h' =>
    (singleGrammar_parse_spec key h).2.symm.trans (singleGrammar_parse_spec key h').2,
    fun hist hne => ?_⟩
  cases hp : (singleGrammar P key sys).parse hist ByteArray.empty with
  | none => rfl
  | some m =>
    exfalso
    obtain ⟨hv, hb⟩ := singleGrammar_parse_spec key hp
    obtain rfl := eq_nil_of_obs3ListBytes_empty hb
    have hl : hist.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.mp h0)
    unfold ValidS at hv
    simp only [hl, ↓reduceIte, List.map_nil] at hv
    exact kindsAtS_nil _ hv

end Grammar

/-! ## The chain of a single proof -/

section Chain

/-- **The chain of a single proof**: the rounds of `shardChainUM` with no shard index in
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

variable {P : Profile} {sys : System Goldilocks Digest} (key : Key)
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
    histShapeS P sys (histOf ms n) =
      starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        proof.active proof.logDegrees := by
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
    (hshape : shape = starkShape sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) proof.active proof.logDegrees) (i : ℕ) :
    (singleGrammar P key sys).sched (histOf ms (i + 1)) = schedAtU multiTail sys.fri shape i := by
  rw [singleGrammar_sched]
  rcases i with _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [histShapeS_chain hN hNp hhdr h0 (by omega), hshape]

theorem roundOKS_chain {IP CP : Type} (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    {claims : Array (Array Goldilocks)}
    (hhdr : HeaderOk sys P.bounds.toBounds ⟨proof.active, proof.stage1Commit, proof.logDegrees,
      claims⟩)
    {β γ : GoldilocksExt3} {oclaims : Array (CommitmentOpening GoldilocksExt3 Digest)}
    (hshape : claimShape oclaims = starkShape sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) proof.active proof.logDegrees)
    (hvne : (claimValues oclaims).toList ≠ []) (hfne : proof.openingProof.finalPoly.size ≠ 0)
    (i : ℕ) (hi : i ≤ roundsM sys.fri (claimShape oclaims) + 5) :
    RoundOK (singleGrammar P key sys)
      (shardChainS (firstMessage sys proof claims) β γ proof oclaims sys.fri) i := by
  set ms := shardChainS (firstMessage sys proof claims) β γ proof oclaims sys.fri with hms
  have hval : ValidS P sys (histOf ms i) (ms i) := by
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
    · rw [histShapeS_chain hN hNp hhdr rfl (by omega), ← hshape]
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
  refine ⟨singleGrammar_parse key hN hNp hval, ?_⟩
  rw [length_digestsIn, singleGrammar_maxDigests]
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
  · rw [histShapeS_chain hN hNp hhdr rfl (by omega), ← hshape] at hval
    change KindsAtM sys.fri (claimShape oclaims) (j + 6) _ at hval
    simp only [KindsAtM] at hval
    by_cases hj : j < roundsM sys.fri (claimShape oclaims)
    · simp only [hj, ↓reduceIte] at hval
      rw [hval]; split <;> simp
    · simp only [hj, ↓reduceIte] at hval
      obtain ⟨-, -, a, ha⟩ := hval
      rw [ha]; split <;> simp [hc1, hc0]

end Chain

/-! ## The check after the lookup challenges -/

section Single

variable {P : Profile} {key : Key} {sys : System Goldilocks Digest} {l : Log ByteAns}
  {fslots slots : ℕ} {s₀ : Digest} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}

theorem finalPoly_ne_of_checkAfterChallengesTensorMultiArity {σ : Type}
    {iM : Mmcs Goldilocks Digest} {fM : Mmcs GoldilocksExt3 Digest}
    {C : Challenger σ Goldilocks GoldilocksExt3 Digest} {sys : System Goldilocks Digest} {s : σ}
    {β γ acc : GoldilocksExt3}
    {proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof}
    (h : checkAfterChallengesTensorMultiArity iM fM C sys proof s β γ acc = true) :
    proof.openingProof.finalPoly.size ≠ 0 := by
  unfold checkAfterChallengesTensorMultiArity at h
  simp only [Bool.and_eq_true, verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule] at h
  exact finalPoly_ne_of_shapeOkMultiArity h.1.2.2.1

/-- `singleS_joint`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem singleS_jointWith {qlog : Stark.Circuit Goldilocks → ℕ} (hc : CouplingFacts .v6Single l (singleGrammar P key sys) s₀ f)
    (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    {claims : Array (Array Goldilocks)}
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hhdr : HeaderOk sys P.bounds.toBounds ⟨proof.active, proof.stage1Commit, proof.logDegrees,
      claims⟩)
    (hshape : shapeOkWith qlog sys proof = true)
    {β γ acc : GoldilocksExt3}
    {ms0 : ℕ → RawMsg} (h0 : ms0 0 = firstMessage sys proof claims) (h1 : ms0 1 = [.ext β])
    {s : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (hA : RA .v6Single l (singleGrammar P key sys) ms0 2 [.ext γ] s t)
    (h : checkAfterChallengesTensorMultiArity iM fM (strictLog .v6Single l) sys proof
      (some s) β γ acc = true) :
    checkAfterChallengesTensorMultiArity iM fM (idealChal s₀ f) sys proof t β γ acc = true := by
  have hNA := noneAbsorbing_strictLog .v6Single l
  have hf0 : 0 < fslots := by omega
  have hs0 : 0 < slots := by omega
  have hfne := finalPoly_ne_of_checkAfterChallengesTensorMultiArity h
  cases hst : (mainChallenges (strictLog .v6Single l) (some s) proof).state with
  | none =>
    rw [hNA.checkAfterChallengesTensorMultiArity_of_none _ _ sys proof _ β γ acc hst] at h
    exact absurd h Bool.false_ne_true
  | some sζ =>
  set ζ := (mainChallenges (strictLog .v6Single l) (some s) proof).zeta with hζ
  set oclaims := openingClaims sys proof ζ with hclaims
  set ms := shardChainS (firstMessage sys proof claims) β γ proof oclaims sys.fri with hms
  have hshapeC : claimShape oclaims = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) proof.active
        proof.logDegrees := by
    rw [hclaims, claimShape_openingClaimsWith sys proof hshape ζ]
  have hok := roundOKS_chain key hN hNp proof hhdr (β := β) (γ := γ) hshapeC
    ((claimValues_openingClaims_ne_nil'With (qlog := qlog)) sys proof hshape ζ) hfne
  have hsch := schedS_chain key hN hNp hhdr (ms := ms) rfl hshapeC
  have hA' : RA .v6Single l (singleGrammar P key sys) ms 2 [.ext γ] s t := by
    refine hA.congr fun j hj => ?_
    rcases j with _ | _ | j
    · exact h0
    · exact h1
    · omega
  obtain ⟨hα, hζ', hS4⟩ := mainChallenges_joint s₀ f hc hf0 proof hA' rfl rfl
    (hok 2 (by omega)) (hok 3 (by omega)) (hsch 2) (hsch 3) hst
  unfold checkAfterChallengesTensorMultiArity at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rw [hst] at h
  rw [← hα, ← hζ']
  obtain ⟨⟨⟨hz, htc⟩, hvc⟩, hco⟩ := h
  refine ⟨⟨⟨hz, htc⟩, ?_⟩, hco⟩
  have htc' := htc
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at htc'
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hR : ∀ r, 3 + 1 + r + 1 = r + 5 := fun r => by omega
  refine verifyClaimsFromTensorMultiArity_joint s₀ f hc hf0 hs0 _ _ sys.fri oclaims
    proof.openingProof (j := 3) (by rw [hsch 3]; exact hS4)
    (by rw [hsch 3]; exact List.cons_ne_nil _ _)
    rfl ((claimValues_openingClaims_ne_nil'With (qlog := qlog)) sys proof hshape ζ)
    (hsch 4) (hok 4 (by omega)) ((ByteQueries.tensor_le_of_tensorCapOk htc).trans hfslots)
    (by
      rw [hshapeC]
      exact pos_tensorChallenges_starkShape sys _ hact_ne proof.logDegrees)
    (fun r hr => ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ (by omega) (lt_of_le_of_lt htc'.1 (by norm_num)) hvc
  · rw [hR r]
    simp only [hms, shardChainS, hr, ↓reduceIte]
  · rw [hR r, hsch (r + 5)]
    simp only [schedAtU, multiTail, schedAtM, hr, ↓reduceIte]
  · rw [hR r]
    exact hok (r + 5) (by omega)
  · rw [hR]
    simp only [hms, shardChainS, lt_irrefl, ↓reduceIte]
  · rw [hR, hsch]
    simp only [schedAtU, multiTail, schedAtM, lt_irrefl, ↓reduceIte]
  · rw [hR]
    exact hok _ le_rfl

/-- **The check of a single proof**: from the states related after `γ`, the check after the
lookup challenges that accepts with the log-strict challenger accepts with the ideal
challenger. -/
theorem singleS_joint (hc : CouplingFacts .v6Single l (singleGrammar P key sys) s₀ f)
    (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    {claims : Array (Array Goldilocks)}
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hhdr : HeaderOk sys P.bounds.toBounds ⟨proof.active, proof.stage1Commit, proof.logDegrees,
      claims⟩)
    (hshape : shapeOk sys proof = true)
    {β γ acc : GoldilocksExt3}
    {ms0 : ℕ → RawMsg} (h0 : ms0 0 = firstMessage sys proof claims) (h1 : ms0 1 = [.ext β])
    {s : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (hA : RA .v6Single l (singleGrammar P key sys) ms0 2 [.ext γ] s t)
    (h : checkAfterChallengesTensorMultiArity iM fM (strictLog .v6Single l) sys proof
      (some s) β γ acc = true) :
    checkAfterChallengesTensorMultiArity iM fM (idealChal s₀ f) sys proof t β γ acc = true :=
  singleS_jointWith (qlog := Stark.quotientLog) (hc := hc) (hN := hN) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (iM := iM) (fM := fM) (proof := proof) (hhdr := hhdr) (hshape := hshape) (h0 := h0) (h1 := h1) (hA := hA) (h := h)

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

/-- `verifyTensorMultiArity_eq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyTensorMultiArity_eqWith {qlog : Stark.Circuit Goldilocks → ℕ} (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (init : σ) (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    verifyTensorMultiArityWith qlog iM fM C init sys claims proof =
      ((shapeOkWith qlog sys proof && residual proof == 0) &&
        ((claimsAccumulator (lcOfS C init sys claims proof).1
            (lcOfS C init sys claims proof).2.1 claims).1 &&
          checkAfterChallengesTensorMultiArity iM fM C sys proof
            (lcOfS C init sys claims proof).2.2 (lcOfS C init sys claims proof).1
            (lcOfS C init sys claims proof).2.1
            (claimsAccumulator (lcOfS C init sys claims proof).1
              (lcOfS C init sys claims proof).2.1 claims).2)) :=
  rfl

/-- The single-proof verifier, as its parts. -/
theorem verifyTensorMultiArity_eq (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (init : σ) (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    verifyTensorMultiArity iM fM C init sys claims proof =
      ((shapeOk sys proof && residual proof == 0) &&
        ((claimsAccumulator (lcOfS C init sys claims proof).1
            (lcOfS C init sys claims proof).2.1 claims).1 &&
          checkAfterChallengesTensorMultiArity iM fM C sys proof
            (lcOfS C init sys claims proof).2.2 (lcOfS C init sys claims proof).1
            (lcOfS C init sys claims proof).2.1
            (claimsAccumulator (lcOfS C init sys claims proof).1
              (lcOfS C init sys claims proof).2.1 claims).2)) :=
  verifyTensorMultiArity_eqWith (qlog := Stark.quotientLog) (iM := iM) (fM := fM) (C := C) (init := init) (sys := sys) (claims := claims) (proof := proof)

/-- `verifyTensorMultiArity_of_joint`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyTensorMultiArity_of_jointWith {qlog : Stark.Circuit Goldilocks → ℕ} (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest)
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (C' : Challenger σ' Goldilocks GoldilocksExt3 Digest) (init : σ) (init' : σ')
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hb : (lcOfS C' init' sys claims proof).1 = (lcOfS C init sys claims proof).1)
    (hg : (lcOfS C' init' sys claims proof).2.1 = (lcOfS C init sys claims proof).2.1)
    (hsh : checkAfterChallengesTensorMultiArity iM fM C sys proof
        (lcOfS C init sys claims proof).2.2 (lcOfS C init sys claims proof).1
        (lcOfS C init sys claims proof).2.1
        (claimsAccumulator (lcOfS C init sys claims proof).1
          (lcOfS C init sys claims proof).2.1 claims).2 = true →
      checkAfterChallengesTensorMultiArity iM fM C' sys proof
        (lcOfS C' init' sys claims proof).2.2 (lcOfS C init sys claims proof).1
        (lcOfS C init sys claims proof).2.1
        (claimsAccumulator (lcOfS C init sys claims proof).1
          (lcOfS C init sys claims proof).2.1 claims).2 = true)
    (h : verifyTensorMultiArityWith qlog iM fM C init sys claims proof = true) :
    verifyTensorMultiArityWith qlog iM fM C' init' sys claims proof = true := by
  rw [verifyTensorMultiArity_eqWith] at h ⊢
  rw [hb, hg]
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨hpre, hacc, hcheck⟩ := h
  exact ⟨hpre, hacc, hsh hcheck⟩

/-- **The verdict of the single-proof verifier reads the challenger through `β`, `γ` and the
check after them.** -/
theorem verifyTensorMultiArity_of_joint (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest)
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (C' : Challenger σ' Goldilocks GoldilocksExt3 Digest) (init : σ) (init' : σ')
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hb : (lcOfS C' init' sys claims proof).1 = (lcOfS C init sys claims proof).1)
    (hg : (lcOfS C' init' sys claims proof).2.1 = (lcOfS C init sys claims proof).2.1)
    (hsh : checkAfterChallengesTensorMultiArity iM fM C sys proof
        (lcOfS C init sys claims proof).2.2 (lcOfS C init sys claims proof).1
        (lcOfS C init sys claims proof).2.1
        (claimsAccumulator (lcOfS C init sys claims proof).1
          (lcOfS C init sys claims proof).2.1 claims).2 = true →
      checkAfterChallengesTensorMultiArity iM fM C' sys proof
        (lcOfS C' init' sys claims proof).2.2 (lcOfS C init sys claims proof).1
        (lcOfS C init sys claims proof).2.1
        (claimsAccumulator (lcOfS C init sys claims proof).1
          (lcOfS C init sys claims proof).2.1 claims).2 = true)
    (h : verifyTensorMultiArity iM fM C init sys claims proof = true) :
    verifyTensorMultiArity iM fM C' init' sys claims proof = true :=
  verifyTensorMultiArity_of_jointWith (qlog := Stark.quotientLog) (iM := iM) (fM := fM) (C := C) (C' := C') (init := init) (init' := init') (sys := sys) (claims := claims) (proof := proof) (hb := hb) (hg := hg) (hsh := hsh) (h := h)

/-- `verifyTensorMultiArity_of_lookup_none`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyTensorMultiArity_of_lookup_noneWith {qlog : Stark.Circuit Goldilocks → ℕ} {C : Challenger (Option σ) Goldilocks
    GoldilocksExt3 Digest} (hC : NoneAbsorbing C)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest) (init : Option σ)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (lcOfS C init sys claims proof).2.2 = none) :
    verifyTensorMultiArityWith qlog iM fM C init sys claims proof = false := by
  rw [verifyTensorMultiArity_eqWith, hfail,
    hC.checkAfterChallengesTensorMultiArity_of_none iM fM sys proof none _ _ _
      (hC.mainChallenges_none proof)]
  simp

/-- A `none` after the lookup challenges makes the single-proof verifier reject. -/
theorem verifyTensorMultiArity_of_lookup_none {C : Challenger (Option σ) Goldilocks
    GoldilocksExt3 Digest} (hC : NoneAbsorbing C)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest) (init : Option σ)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (lcOfS C init sys claims proof).2.2 = none) :
    verifyTensorMultiArity iM fM C init sys claims proof = false :=
  verifyTensorMultiArity_of_lookup_noneWith (qlog := Stark.quotientLog) (hC := hC) (iM := iM) (fM := fM) (init := init) (sys := sys) (claims := claims) (proof := proof) (hfail := hfail)

end Verdict

/-! ## The walk -/

section Walk

/-- `single_walk`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem single_walkWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Single l (singleGrammar P key sys) s₀ f)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hcov : Admissible.preambleCoveredOk P.bounds
      ⟨#[⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩], #[]⟩ = true)
    (hstrict : verifyTensorMultiArityWith qlog iM fM (strictLog .v6Single l) (some (v6SingleInit key)) sys
      claims proof = true) :
    verifyTensorMultiArityWith qlog iM fM
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys claims proof = true := by
  have hNA := noneAbsorbing_strictLog .v6Single l
  have hN := boundsLE_boundsMax sys P.bounds
  obtain ⟨-, hhdrs, -, -⟩ := Admissible.preambleCoveredOk_spec hcov
  have hcl := hhdrs ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩
    (Array.mem_toList_iff.mp (List.mem_singleton.mpr rfl))
  set m0 : RawMsg := firstMessage sys proof claims
  rcases hlc : lookupChallenges (strictLog .v6Single l)
      ((strictLog .v6Single l).observeAll (some (v6SingleInit key)) m0) with
    ⟨β, γ, _ | sγ⟩
  · exfalso
    have hlc0 : lcOfS (strictLog .v6Single l) (some (v6SingleInit key)) sys claims proof =
        (β, γ, none) := hlc
    have := (verifyTensorMultiArity_of_lookup_noneWith (qlog := qlog)) hNA iM fM
      (some (v6SingleInit key)) sys claims proof (by rw [hlc0])
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  have hlc0 : lcOfS (strictLog .v6Single l) (some (v6SingleInit key)) sys claims proof =
      (β, γ, some sγ) := hlc
  have hs := hstrict
  rw [verifyTensorMultiArity_eqWith, hlc0] at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨hshape, -⟩, -, hchk⟩ := hs
  have hhdr : HeaderOk sys P.bounds.toBounds
      ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ :=
    (headerOk_ofWith (qlog := qlog)) hshape rfl rfl hcl.1 hcl.2
  have hinit := v6SingleInit_eq_absorbing key
  rw [hinit] at hlc
  set oclaims0 := openingClaims sys proof 0
  have hshape0 : claimShape oclaims0 = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) proof.active
        proof.logDegrees :=
    (claimShape_openingClaimsWith (qlog := qlog)) sys proof hshape 0
  have hfne : proof.openingProof.finalPoly.size ≠ 0 :=
    finalPoly_ne_of_checkAfterChallengesTensorMultiArity hchk
  have hok0 := roundOKS_chain key hN hNp proof hhdr (β := β) (γ := γ) hshape0
    ((claimValues_openingClaims_ne_nil'With (qlog := qlog)) sys proof hshape 0) hfne
  have hsch0 := schedS_chain key hN hNp hhdr
    (ms := shardChainS m0 β γ proof oclaims0 sys.fri) rfl hshape0
  obtain ⟨hβI, hγI, hA⟩ := prefixU_joint (G := singleGrammar P key sys)
    (ms := shardChainS m0 β γ proof oclaims0 sys.fri) s₀ f hc (by omega)
    (hok0 0 (by omega)) (hok0 1 (by omega)) (hsch0 0) (hsch0 1) hlc rfl
  have hβI' : (lcOfS (idealChal s₀ f) UStateTensor.init sys claims proof).1 = β := hβI
  have hγI' : (lcOfS (idealChal s₀ f) UStateTensor.init sys claims proof).2.1 = γ := hγI
  have hA' : RA .v6Single l (singleGrammar P key sys)
      (shardChainS m0 β γ proof oclaims0 sys.fri)
      2 [.ext γ] sγ (lcOfS (idealChal s₀ f) UStateTensor.init sys claims proof).2.2 := hA
  refine (verifyTensorMultiArity_of_jointWith (qlog := qlog)) iM fM
    (strictLog .v6Single l) (idealChal s₀ f) (some (v6SingleInit key)) UStateTensor.init sys
    claims proof (by rw [hlc0, hβI']) (by rw [hlc0, hγI']) ?_ hstrict
  intro hsx
  rw [hlc0] at hsx ⊢
  exact (singleS_jointWith (qlog := qlog)) hc hN hNp hfslots hslots iM fM proof hhdr hshape rfl rfl hA' hsx

/-- **The walk of the single-proof verifier.** The single-proof verifier that accepts, with the
log-strict challenger of a log whose rounds carry the challenges of `f`, a proof and claims within
the size bounds of the profile accepts them with the ideal challenger of `f`, for any commitment
schemes. -/
theorem single_walk {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Single l (singleGrammar P key sys) s₀ f)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hcov : Admissible.preambleCoveredOk P.bounds
      ⟨#[⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩], #[]⟩ = true)
    (hstrict : verifyTensorMultiArity iM fM (strictLog .v6Single l) (some (v6SingleInit key)) sys
      claims proof = true) :
    verifyTensorMultiArity iM fM
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys claims proof = true :=
  single_walkWith (qlog := Stark.quotientLog) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (hc := hc) (iM := iM) (fM := fM) (claims := claims) (proof := proof) (hcov := hcov) (hstrict := hstrict)

end Walk

/-! ## The grammar of the single-proof transcripts of a family of fixed-trace commitments -/

section Family

variable (P : Profile) (key : Key) (sys : System Goldilocks Digest)

/-- The digest a first message of the single-proof verifier carries after the sizes of the system
and one activation bit per circuit: the fixed-trace commitment of a first message under
`sys.withFixedCommit d`. -/
def fixedKeyOfS (m : RawMsg) : Option Digest :=
  match m[(shapeMessage (EF := GoldilocksExt3) sys).length + sys.circuits.size]? with
  | some (.digest d) => some d
  | _ => none

/-- The commitment the first round of a single-proof history carries, or the default digest. -/
def commitOfS (hist : List RawMsg) : Digest :=
  (fixedKeyOfS sys (hist.getD 0 [])).getD default

/-- The member of the family a single-proof history names. -/
def sysOfS (hist : List RawMsg) : System Goldilocks Digest :=
  sys.withFixedCommit (commitOfS sys hist)

/-- The first messages the family grammar admits: those of a single proof of some member. -/
def Valid0S (m : RawMsg) : Prop :=
  ∃ d, ValidS P (sys.withFixedCommit d) [] m

open Classical in
/-- **The grammar of the single-proof verifier for the family `sys.withFixedCommit d`**: round
`0` is the first message of a single proof of any member; the later rounds are read by the
single-proof grammar of the member whose commitment the first round carries. -/
noncomputable def singleGrammarFam : Grammar where
  initBytes := (v6SingleInit key).input
  parse hist bytes :=
    if hist = [] then
      if h : ∃ m, Valid0S P sys m ∧ obs3ListBytes m = bytes then some (Classical.choose h)
      else none
    else (singleGrammar P key (sysOfS sys hist)).parse hist bytes
  sched L := (singleGrammar P key (sysOfS sys L)).sched L
  maxDigests := 2

variable {P key sys}

/-- The first message of a single proof under `sys.withFixedCommit d` carries `d`. -/
theorem fixedKeyOfS_singleHeaderMessage (d : Digest) {h : ShardHeader Goldilocks Digest}
    (hact : h.active.size = sys.circuits.size) :
    fixedKeyOfS sys (singleHeaderMessage (sys.withFixedCommit d) h) = some d := by
  unfold fixedKeyOfS
  rw [singleHeaderMessage_eq', shapeMessage_withFixedCommit]
  have hl : (activeMessage (F := Goldilocks) (EF := GoldilocksExt3) (D := Digest)
      h.active).length = sys.circuits.size := by
    simp [activeMessage, hact]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [hl]), hl, Nat.sub_self]
  simp [fixedMessage, System.withFixedCommit]

theorem commitOfS_of_head {hist : List RawMsg} {d : Digest} {h : ShardHeader Goldilocks Digest}
    (hact : h.active.size = sys.circuits.size)
    (hh : hist.getD 0 [] = singleHeaderMessage (sys.withFixedCommit d) h) :
    commitOfS sys hist = d := by
  unfold commitOfS
  rw [hh, fixedKeyOfS_singleHeaderMessage d hact]
  rfl

theorem singleGrammarFam_parse_cons (hist : List RawMsg) (hne : hist ≠ []) (b : ByteArray) :
    (singleGrammarFam P key sys).parse hist b =
      (singleGrammar P key (sysOfS sys hist)).parse hist b := by
  show (if hist = [] then _ else _) = _
  simp only [hne, ↓reduceIte]

theorem singleGrammarFam_sched (L : List RawMsg) :
    (singleGrammarFam P key sys).sched L = (singleGrammar P key (sysOfS sys L)).sched L :=
  rfl

open Classical in
theorem singleGrammarFam_parse_nil_eq (b : ByteArray) :
    (singleGrammarFam P key sys).parse [] b =
      if h : ∃ m, Valid0S P sys m ∧ obs3ListBytes m = b then some (Classical.choose h)
      else none := by
  show (if ([] : List RawMsg) = [] then (if h : ∃ m, Valid0S P sys m ∧ obs3ListBytes m = b
    then some (Classical.choose h) else none) else
      (singleGrammar P key (sysOfS sys [])).parse [] b) = _
  simp only [↓reduceIte]

theorem singleGrammarFam_parse_nil_spec {b : ByteArray} {m : RawMsg}
    (h : (singleGrammarFam P key sys).parse [] b = some m) :
    Valid0S P sys m ∧ obs3ListBytes m = b := by
  rw [singleGrammarFam_parse_nil_eq] at h
  split at h
  · next hex =>
    cases h
    exact Classical.choose_spec hex
  · cases h

theorem validS_nil_iff {sys' : System Goldilocks Digest} {m : RawMsg} :
    ValidS P sys' [] m ↔
      ∃ h, HeaderOk sys' P.bounds.toBounds h ∧ m = singleHeaderMessage sys' h := by
  unfold ValidS
  simp only [List.length_nil, ↓reduceIte]

/-- **First messages of single proofs under any two commitments with the same bytes are equal**,
within the size bounds: the bytes of the commitment sit right after the bytes of the sizes of the
system and of one activation bit per circuit, which do not depend on it. -/
theorem valid0S_unique {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {m m' : RawMsg} (h : Valid0S P sys m)
    (h' : Valid0S P sys m') (e : obs3ListBytes m = obs3ListBytes m') : m = m' := by
  obtain ⟨d, hv⟩ := h
  obtain ⟨d', hv'⟩ := h'
  obtain ⟨hd, hhd, rfl⟩ := validS_nil_iff.mp hv
  obtain ⟨hd', hhd', rfl⟩ := validS_nil_iff.mp hv'
  have e' : obs3ListBytes (singleHeaderMessage (sys.withFixedCommit d) hd : RawMsg) ++
      ByteArray.empty =
      obs3ListBytes (singleHeaderMessage (sys.withFixedCommit d') hd' : RawMsg) ++
        ByteArray.empty := by
    rw [e]
  rw [singleHeaderMessage_eq', singleHeaderMessage_eq', shapeMessage_withFixedCommit,
    shapeMessage_withFixedCommit] at e'
  obtain ⟨-, e'⟩ := bytes_append_inj rfl e'
  simp only [activeMessage] at e'
  obtain ⟨-, e'⟩ := map_append_inj (valid := fun _ => True) (κ := 0) (fun _ => rfl)
    (fun _ _ _ _ hb => bit_inj_exec goldilocksBase_refines_fp3 hb) (l := hd.active.toList)
    (l' := hd'.active.toList)
    (by rw [Array.length_toList, Array.length_toList, hhd.active, hhd'.active]; rfl)
    (fun _ _ => trivial) (fun _ _ => trivial) e'
  simp only [fixedMessage, System.withFixedCommit, List.cons_append, List.nil_append] at e'
  obtain ⟨hdd, -⟩ := bytes_cons_inj e' rfl
  obtain rfl : d = d' := Observation.digest.inj hdd
  have hN' : BoundsLE (sys.withFixedCommit d) P.bounds.toBounds N :=
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
  rw [singleHeaderMessage_bytes_injective hNp hN' hhd hhd' e]

theorem singleGrammarFam_parse_nil {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {m : RawMsg} (h : Valid0S P sys m) :
    (singleGrammarFam P key sys).parse [] (obs3ListBytes m) = some m := by
  rw [singleGrammarFam_parse_nil_eq]
  split
  · next hex =>
    exact congrArg some (valid0S_unique hN hNp (Classical.choose_spec hex).1 h
      (Classical.choose_spec hex).2)
  · next hex => exact absurd ⟨m, h, rfl⟩ hex

/-- **The family grammar agrees with the single-proof grammar of every member**, for every key
whose initial buffer is that of the family. -/
theorem singleGrammarFam_agrees {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {key' : Key}
    (hkey : (v6SingleInit key').input = (v6SingleInit key).input) (d : Digest) :
    Agrees (singleGrammarFam P key sys) (singleGrammar P key' (sys.withFixedCommit d)) := by
  refine ⟨hkey.symm, fun hs hp => ?_⟩
  cases hs with
  | nil =>
    refine ⟨fun j hj => absurd hj (by simp), fun k hk hk' => ?_⟩
    simp only [List.length_nil] at hk'
    omega
  | cons m0 rest =>
    obtain ⟨h0, -, -⟩ := hp 0 (by simp)
    simp only [List.take_zero, List.getElem_cons_zero] at h0
    obtain ⟨hv, -⟩ := singleGrammar_parse_spec key' h0
    obtain ⟨hdr, hhdr, hm0⟩ := validS_nil_iff.mp hv
    have hv0 : Valid0S P sys m0 := ⟨d, validS_nil_iff.mpr ⟨hdr, hhdr, hm0⟩⟩
    have hsys : ∀ k, 0 < k → sysOfS sys ((m0 :: rest).take k) = sys.withFixedCommit d := by
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      unfold sysOfS
      rw [commitOfS_of_head (sys := sys) (h := hdr) hhdr.active
        (by rw [List.take_succ_cons]; exact hm0)]
    have hsch : ∀ k, 0 < k → (singleGrammarFam P key sys).sched ((m0 :: rest).take k) =
        (singleGrammar P key' (sys.withFixedCommit d)).sched ((m0 :: rest).take k) := by
      intro k hk
      rw [singleGrammarFam_sched, hsys k hk]
      rfl
    refine ⟨fun j hj => ?_, fun k hk _ => hsch k hk⟩
    obtain ⟨h₁, h₂, h₃⟩ := hp j hj
    refine ⟨?_, h₂, by rw [hsch (j + 1) (Nat.succ_pos j)]; exact h₃⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [List.take_zero, List.getElem_cons_zero]
      exact singleGrammarFam_parse_nil hN hNp hv0
    · have hne : (m0 :: rest).take j ≠ [] := by
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [List.take_succ_cons]
        exact List.cons_ne_nil _ _
      rw [singleGrammarFam_parse_cons _ hne, hsys j hj0]
      have e : (singleGrammar P key (sys.withFixedCommit d)).parse =
          (singleGrammar P key' (sys.withFixedCommit d)).parse := rfl
      rw [e]
      exact h₁

/-- `singleGrammarFam_walk`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem singleGrammarFam_walkWith {qlog : Stark.Circuit Goldilocks → ℕ} {key' : Key}
    (hkey : (v6SingleInit key').input = (v6SingleInit key).input)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ d : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Single l (singleGrammarFam P key sys) s₀ f)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hcov : Admissible.preambleCoveredOk P.bounds
      ⟨#[⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩], #[]⟩ = true)
    (hstrict : verifyTensorMultiArityWith qlog iM fM (strictLog .v6Single l) (some (v6SingleInit key'))
      (sys.withFixedCommit d) claims proof = true) :
    verifyTensorMultiArityWith qlog iM fM
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init (sys.withFixedCommit d) claims proof = true :=
  single_walkWith (qlog := qlog) (sys := sys.withFixedCommit d) hNp hfslots hslots s₀
    (couplingFacts_of_agrees .v6Single l
      (singleGrammarFam_agrees (boundsLE_boundsMax sys P.bounds) hNp hkey d) hc)
    iM fM claims proof hcov hstrict

/-- **The walk of the single-proof verifier for the family grammar and every member of the
family**: the single-proof verifier of the member `sys.withFixedCommit d`, from the initial state
of a key with the initial buffer of the family, that accepts with the log-strict challenger of a
log whose rounds carry the challenges of `f` for the family grammar accepts with the ideal
challenger. -/
theorem singleGrammarFam_walk {key' : Key}
    (hkey : (v6SingleInit key').input = (v6SingleInit key).input)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ d : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Single l (singleGrammarFam P key sys) s₀ f)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hcov : Admissible.preambleCoveredOk P.bounds
      ⟨#[⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩], #[]⟩ = true)
    (hstrict : verifyTensorMultiArity iM fM (strictLog .v6Single l) (some (v6SingleInit key'))
      (sys.withFixedCommit d) claims proof = true) :
    verifyTensorMultiArity iM fM
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init (sys.withFixedCommit d) claims proof = true :=
  singleGrammarFam_walkWith (qlog := Stark.quotientLog) (hkey := hkey) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (d := d) (hc := hc) (iM := iM) (fM := fM) (claims := claims) (proof := proof) (hcov := hcov) (hstrict := hstrict)

variable (P key sys)

/-- The properties of the family grammar that the coupling of the transcript simulator reads. -/
theorem singleGrammarFam_props :
    32 ≤ (singleGrammarFam P key sys).initBytes.size ∧
      (∀ hist b b' m, (singleGrammarFam P key sys).parse hist b = some m →
        (singleGrammarFam P key sys).parse hist b' = some m → b = b') ∧
      ∀ hist, hist ≠ [] → (singleGrammarFam P key sys).parse hist ByteArray.empty = none := by
  refine ⟨singleGrammar_initBytes_size P key sys, fun hist b b' m h h' => ?_,
    fun hist hne => ?_⟩
  · by_cases hnil : hist = []
    · subst hnil
      exact (singleGrammarFam_parse_nil_spec h).2.symm.trans
        (singleGrammarFam_parse_nil_spec h').2
    · rw [singleGrammarFam_parse_cons _ hnil] at h h'
      exact (singleGrammar_parse_spec key h).2.symm.trans (singleGrammar_parse_spec key h').2
  · rw [singleGrammarFam_parse_cons _ hne]
    exact (singleGrammar_props P key (sysOfS sys hist)).2.2 hist hne

theorem singleGrammarFam_maxDigests : (singleGrammarFam P key sys).maxDigests = 2 :=
  rfl

end Family

end Cryptix.CertiFRI.P3.UnpinnedWalkSingle
