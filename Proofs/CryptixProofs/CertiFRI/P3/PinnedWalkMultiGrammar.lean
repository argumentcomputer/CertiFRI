import CryptixProofs.CertiFRI.P3.PinnedWalkChain

/-!
# The grammar of the variable-arity pinned byte-level verifier

`pinnedGrammarM P key sys`: the grammar (`TranscriptSim.Grammar`) of the transcript of
`Stark.verifyBatchPinned true` (`Cryptix/CertiFRI/Stark/Pinned.lean`), the pinned batch verifier whose
opening proofs fold with variable arity (`Fri.verifyClaimsFromTensorMultiArity`). Its rounds are
those of the binary grammar (`P3/PinnedWalkGrammar.lean`) with the folding rounds counted by the
canonical arity schedule of the opening shape:

| round | message | samples |
|---|---|---|
| `0` to `5` | as for the binary verifier | as for the binary verifier |
| `6 + r`, `r < R` | `[digest commit_r]`, then the witness if `commitPowBits ≠ 0` | a word if `commitPowBits ≠ 0`, the folding challenge |
| `6 + R` | `finalMessageMulti arities finalPoly`, then the witness if `queryPowBits ≠ 0` | a word if `queryPowBits ≠ 0`, `numQueries` words |

with `arities = scheduleOfShape sys.fri shape` and `R = arities.length` (`roundsM`). A folding
round of arity `2 ^ a` absorbs one commitment and samples one folding challenge, whatever `a`: the
arity enters the transcript only through the final message, which absorbs the coefficients of the
final polynomial (extension elements) and then one base element `a` per round. The kinds of the
final message are therefore those of the binary verifier with `R` rounds, and the round model of
the binary grammar covers the variable-arity transcript once `R` is the length of the schedule.
The schedule is a function of the opening shape, which the grammar reads off rounds `0` and `3`
(`histShape`), so the grammar knows `R` before round `6`.

## Contents

* `pinnedGrammarM`, with the three facts the coupling reads: `pinnedGrammarM_initBytes_size`,
  `pinnedGrammarM_parse_inj`, `pinnedGrammarM_parse_empty`;
* `shardChainM`: the messages of the rounds of shard `k`; `sched_chainM`, `roundOK_chainM`: the
  grammar schedules and parses every round of the chain.
-/

namespace Cryptix.CertiFRI.P3.PinnedWalkMulti

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript
open PinnedWalk

/-! ## The grammar -/

section Grammar

/-- The number of folding rounds of the variable-arity opening proof of the shape `shape`: the
length of its canonical arity schedule. -/
def roundsM (params : FriParams) (shape : ClaimShape) : ℕ :=
  (scheduleOfShape params shape).length

/-- The samples of round `j` of a shard with opening shape `shape`. -/
def schedAtM (params : FriParams) (shape : ClaimShape) : ℕ → List Bool
  | 0 | 1 | 2 | 3 | 4 => [true]
  | 5 => List.replicate (tensorCount params shape) true
  | j + 6 =>
    if j < roundsM params shape then
      (if params.commitPowBits = 0 then [] else [false]) ++ [true]
    else if j = roundsM params shape then
      (if params.queryPowBits = 0 then [] else [false]) ++ List.replicate params.numQueries false
    else []

/-- The kinds of the message of round `j ≥ 1` of a shard with opening shape `shape`. -/
def KindsAtM (params : FriParams) (shape : ClaimShape) : ℕ → List (Fin 3) → Prop
  | 0, _ => False
  | 1, ks => ks ≠ [] ∧ ks = List.replicate ks.length 1
  | 2, ks => ks = [1]
  | 3, ks => ∃ n, ks = 1 :: 0 :: 2 :: List.replicate n 1
  | 4, ks => ks = [2]
  | 5, ks => ks ≠ [] ∧ ks = List.replicate ks.length 1
  | j + 6, ks =>
    if j < roundsM params shape then ks = 2 :: (if params.commitPowBits = 0 then [] else [0])
    else j = roundsM params shape ∧ ks ≠ [] ∧ ∃ a, ks = List.replicate a 1 ++
      List.replicate (roundsM params shape) 0 ++ (if params.queryPowBits = 0 then [] else [0])

variable (P : Profile) (key : Wire.Key) (sys : System Goldilocks Digest)

/-- The messages the grammar admits after the rounds `hist`. -/
def ValidM (hist : List RawMsg) (m : RawMsg) : Prop :=
  if hist.length = 0 then
    ∃ pre, PreOk sys P.bounds.toBounds pre ∧ m = batchFirstMessage sys pre
  else KindsAtM sys.fri (histShape P sys hist) hist.length (m.map obs3Kind)

open Classical in
/-- **The grammar of the variable-arity pinned byte-level verifier.** -/
noncomputable def pinnedGrammarM : Grammar where
  initBytes := (v6BatchInit key).input
  parse hist bytes :=
    if h : ∃ m, ValidM P sys hist m ∧ obs3ListBytes m = bytes then some (Classical.choose h)
    else none
  sched L := match L.length with
    | 0 => []
    | j + 1 => schedAtM sys.fri (histShape P sys L) j
  maxDigests := P.bounds.shards + 1

theorem pinnedGrammarM_maxDigests : (pinnedGrammarM P key sys).maxDigests = P.bounds.shards + 1 :=
  rfl

theorem pinnedGrammarM_initBytes_size : 32 ≤ (pinnedGrammarM P key sys).initBytes.size :=
  pinnedGrammar_initBytes_size P key sys

theorem pinnedGrammarM_sched (ms : ℕ → RawMsg) (i : ℕ) :
    (pinnedGrammarM P key sys).sched (histOf ms (i + 1)) =
      schedAtM sys.fri (histShape P sys (histOf ms (i + 1))) i := by
  show (match (histOf ms (i + 1)).length with
    | 0 => []
    | j + 1 => schedAtM sys.fri (histShape P sys (histOf ms (i + 1))) j) = _
  rw [length_histOf]

theorem kindsAtM_unique {params : FriParams} {shape : ClaimShape} {j : ℕ}
    {ks ks' : List (Fin 3)} (h : KindsAtM params shape j ks) (h' : KindsAtM params shape j ks')
    (hw : kindsWidth ks = kindsWidth ks') : ks = ks' := by
  rcases j with _ | _ | _ | _ | _ | _ | j
  · exact h.elim
  · simp only [KindsAtM] at h h'
    replace h := h.2
    replace h' := h'.2
    have hl : ks.length = ks'.length := by
      rw [h, h'] at hw
      simp only [kindsWidth_replicate, kindWidth_one] at hw
      omega
    rw [h, h', hl]
  · simp only [KindsAtM] at h h'
    rw [h, h']
  · simp only [KindsAtM] at h h'
    obtain ⟨n, rfl⟩ := h
    obtain ⟨n', rfl⟩ := h'
    simp only [kindsWidth_cons, kindsWidth_replicate, kindWidth_one, kindWidth_zero,
      kindWidth_two] at hw
    have : n = n' := by omega
    rw [this]
  · simp only [KindsAtM] at h h'
    rw [h, h']
  · simp only [KindsAtM] at h h'
    replace h := h.2
    replace h' := h'.2
    have hl : ks.length = ks'.length := by
      rw [h, h'] at hw
      simp only [kindsWidth_replicate, kindWidth_one] at hw
      omega
    rw [h, h', hl]
  · simp only [KindsAtM] at h h'
    by_cases hj : j < roundsM params shape
    · simp only [hj, ↓reduceIte] at h h'
      rw [h, h']
    · simp only [hj, ↓reduceIte] at h h'
      obtain ⟨-, -, a, rfl⟩ := h
      obtain ⟨-, -, a', rfl⟩ := h'
      simp only [kindsWidth_append, kindsWidth_replicate, kindWidth_one] at hw
      have : a = a' := by omega
      rw [this]

theorem kindsAtM_nil {params : FriParams} {shape : ClaimShape} :
    ∀ j, ¬ KindsAtM params shape j []
  | 0, h => h
  | 1, h => h.1 rfl
  | 2, h => by cases h
  | 3, h => by obtain ⟨n, hn⟩ := h; cases hn
  | 4, h => by cases h
  | 5, h => h.1 rfl
  | j + 6, h => by
    simp only [KindsAtM] at h
    by_cases hj : j < roundsM params shape <;> simp [hj] at h

variable {P sys}

/-- **The admitted messages are determined by their bytes.** -/
theorem validM_unique {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N) (hNp : N < Goldilocks.order)
    {hist : List RawMsg} {m m' : RawMsg} (h : ValidM P sys hist m) (h' : ValidM P sys hist m')
    (e : obs3ListBytes m = obs3ListBytes m') : m = m' := by
  unfold ValidM at h h'
  split_ifs at h h' with h0
  · obtain ⟨pre, hpre, rfl⟩ := h
    obtain ⟨pre', hpre', rfl⟩ := h'
    rw [batchFirstMessage_bytes_injective hNp hN hpre hpre' e]
  · have hk := kindsAtM_unique h h' (by rw [← size_obs3ListBytes, ← size_obs3ListBytes, e])
    exact obs3ListBytes_injective hk e

open Classical in
theorem pinnedGrammarM_parse {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {hist : List RawMsg} {m : RawMsg} (h : ValidM P sys hist m) :
    (pinnedGrammarM P key sys).parse hist (obs3ListBytes m) = some m := by
  show (if h : ∃ m', ValidM P sys hist m' ∧ obs3ListBytes m' = obs3ListBytes m then
    some (Classical.choose h) else none) = some m
  split
  · next hex =>
    exact congrArg some (validM_unique hN hNp (Classical.choose_spec hex).1 h
      (Classical.choose_spec hex).2)
  · next hex => exact absurd ⟨m, h, rfl⟩ hex

open Classical in
/-- A parsed message is admitted and has the parsed bytes. -/
theorem pinnedGrammarM_parse_spec {hist : List RawMsg} {b : ByteArray} {m : RawMsg}
    (h : (pinnedGrammarM P key sys).parse hist b = some m) :
    ValidM P sys hist m ∧ obs3ListBytes m = b := by
  change (if h : ∃ m', ValidM P sys hist m' ∧ obs3ListBytes m' = b then
    some (Classical.choose h) else none) = some m at h
  split at h
  · next hex =>
    cases h
    exact Classical.choose_spec hex
  · cases h

/-- **A message is parsed from one byte string only.** -/
theorem pinnedGrammarM_parse_inj (hist : List RawMsg) (b b' : ByteArray) (m : RawMsg)
    (h : (pinnedGrammarM P key sys).parse hist b = some m)
    (h' : (pinnedGrammarM P key sys).parse hist b' = some m) : b = b' :=
  (pinnedGrammarM_parse_spec key h).2.symm.trans (pinnedGrammarM_parse_spec key h').2

/-- **No round after the first is empty.** -/
theorem pinnedGrammarM_parse_empty (hist : List RawMsg) (hne : hist ≠ []) :
    (pinnedGrammarM P key sys).parse hist ByteArray.empty = none := by
  cases hp : (pinnedGrammarM P key sys).parse hist ByteArray.empty with
  | none => rfl
  | some m =>
    exfalso
    obtain ⟨hv, hb⟩ := pinnedGrammarM_parse_spec key hp
    obtain rfl := eq_nil_of_obs3ListBytes_empty hb
    have hl : hist.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.mp h0)
    unfold ValidM at hv
    simp only [hl, ↓reduceIte, List.map_nil] at hv
    exact kindsAtM_nil _ hv

/-- The properties of the grammar the coupling of the transcript simulator reads. -/
theorem pinnedGrammarM_props (P : Profile) (key : Wire.Key) (sys : System Goldilocks Digest) :
    32 ≤ (pinnedGrammarM P key sys).initBytes.size ∧
      (∀ hist b b' m, (pinnedGrammarM P key sys).parse hist b = some m →
        (pinnedGrammarM P key sys).parse hist b' = some m → b = b') ∧
      ∀ hist, hist ≠ [] → (pinnedGrammarM P key sys).parse hist ByteArray.empty = none :=
  ⟨pinnedGrammarM_initBytes_size P key sys, pinnedGrammarM_parse_inj key,
    pinnedGrammarM_parse_empty key⟩

end Grammar

/-! ## The chain of a shard -/

section Chain

/-- **The chain of shard `k`** of the variable-arity pinned verifier. -/
def shardChainM (m0 pm : RawMsg) (β γ : GoldilocksExt3) (k : ℕ) {IP CP : Type}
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

theorem sched_chainM {pre : BatchPreamble Goldilocks Digest}
    (hpre : PreOk sys P.bounds.toBounds pre) {ms : ℕ → RawMsg}
    (h0 : ms 0 = batchFirstMessage sys pre) {k : ℕ} (hk : k ≤ Admissible.boundsMax sys P.bounds)
    {γ : GoldilocksExt3}
    {rest : RawMsg} (h3 : ms 3 = .ext γ :: observeNat k :: rest)
    {hdr : ShardHeader Goldilocks Digest} (hh : pre.headers[k]? = some hdr)
    {shape : ClaimShape}
    (hshape : shape = starkShapePinned sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) hdr.active hdr.logDegrees) (i : ℕ) :
    (pinnedGrammarM P key sys).sched (histOf ms (i + 1)) = schedAtM sys.fri shape i := by
  rw [pinnedGrammarM_sched]
  rcases i with _ | _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [histShape_chain hN hNp hpre h0 hk h3 hh (by omega), hshape]

theorem roundOK_chainM {pre : BatchPreamble Goldilocks Digest}
    (hpre : PreOk sys P.bounds.toBounds pre) {pm : RawMsg} (hpm : ∀ o ∈ pm, obs3Kind o = 1)
    (hpmne : pm ≠ [])
    {β γ : GoldilocksExt3} {k : ℕ} (hk : k ≤ Admissible.boundsMax sys P.bounds) {IP CP : Type}
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    {claims : Array (CommitmentOpening GoldilocksExt3 Digest)}
    {hdr : ShardHeader Goldilocks Digest} (hh : pre.headers[k]? = some hdr)
    (hshape : claimShape claims = starkShapePinned sys (ExtensionOps.degree (F := Goldilocks)
      (EF := GoldilocksExt3)) hdr.active hdr.logDegrees)
    (hvne : (claimValues claims).toList ≠ []) (hfne : proof.openingProof.finalPoly.size ≠ 0) (i : ℕ)
    (hi : i ≤ roundsM sys.fri (claimShape claims) + 6) :
    RoundOK (pinnedGrammarM P key sys)
      (shardChainM (batchFirstMessage sys pre) pm β γ k proof claims sys.fri) i := by
  set ms := shardChainM (batchFirstMessage sys pre) pm β γ k proof claims sys.fri with hms
  have hval : ValidM P sys (histOf ms i) (ms i) := by
    unfold ValidM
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
      show KindsAtM sys.fri (claimShape claims) (j + 6) ((ms (j + 6)).map obs3Kind)
      simp only [KindsAtM, ms, shardChainM]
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
  refine ⟨pinnedGrammarM_parse key hN hNp hval, ?_⟩
  rw [length_digestsIn, pinnedGrammarM_maxDigests]
  unfold ValidM at hval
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
    simp only [KindsAtM] at hval
    by_cases hj : j < roundsM sys.fri (claimShape claims)
    · simp only [hj, ↓reduceIte] at hval
      rw [hval]; split <;> simp
    · simp only [hj, ↓reduceIte] at hval
      obtain ⟨-, -, a, ha⟩ := hval
      rw [ha]; split <;> simp [hc1, hc0]

end Chain

end Cryptix.CertiFRI.P3.PinnedWalkMulti
