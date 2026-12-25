import CryptixProofs.CertiFRI.P3.PinnedWalk
import CryptixProofs.CertiFRI.P3.ByteFaithfulBatch

/-!
# The grammar of the byte-level batch verifier without stage-1 pinning

`unpinnedGrammarWith T P key sys`: the grammar (`TranscriptSim.Grammar`) of the transcript of
`Stark.verifyBatchTensor` (and, with the folding rounds of variable arity in `T`, of
`Stark.verifyBatchTensorMultiArity`) for the system `sys` of the key `key` and the size bounds of
the profile `P`. The rounds of the chain of shard `k` are those of the pinned verifier
(`P3/PinnedWalkGrammar.lean`) without the round of `z₀`:

| round | message | samples |
|---|---|---|
| `0` | `batchFirstMessage sys preamble` | `β` |
| `1` | `[ext β]` | `γ` |
| `2` | `[ext γ, observeNat k] ++ secondMessage proof` | `α` |
| `3` | `[digest quotientCommit]` | `ζ` |
| `4` | the claimed values of the opening claims | `kCol + kOpen` extension elements |
| `5 + j` | round `j` of the opening proof (`FriTail`) | |

For binary folding (`binaryTail`) the opening rounds are those of the pinned grammar: `R` folding
rounds `[digest commit_r]` (then the witness if `commitPowBits ≠ 0`), each sampling a word if
`commitPowBits ≠ 0` and the folding challenge, then the final message (then the witness if
`queryPowBits ≠ 0`), sampling a word if `queryPowBits ≠ 0` and `numQueries` words.

The opening shape of the shard is `starkShape` of its header (`histShapeU`): the preamble is
decoded from round `0` (`PinnedWalk.decodePre`) and the position of the shard from round `2`
(`PinnedWalk.shardOf`). Parsing is as in the pinned grammar: the message of the round after
`hist` that the grammar admits (`ValidU`) and whose bytes are the given bytes; admitted messages
are determined by their bytes.
-/

namespace Cryptix.CertiFRI.P3.UnpinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript
open PinnedWalk

/-! ## The rounds of the opening proof -/

/-- **The rounds of the opening proof** after the claimed values: the samples of round `j` and the
kinds its message may have, for the FRI parameters and the opening shape. Admitted kinds of one
round with the same width in bytes are equal, and no round is empty. -/
structure FriTail where
  /-- The samples of round `j` of the opening proof. -/
  sched : FriParams → ClaimShape → ℕ → List Bool
  /-- The kinds of the message of round `j` of the opening proof. -/
  kinds : FriParams → ClaimShape → ℕ → List (Fin 3) → Prop
  unique : ∀ params shape j ks ks', kinds params shape j ks → kinds params shape j ks' →
    kindsWidth ks = kindsWidth ks' → ks = ks'
  ne_nil : ∀ params shape j, ¬ kinds params shape j []

/-- The rounds of binary FRI: those of the pinned grammar after its claimed values. -/
def binaryTail : FriTail where
  sched params shape j := schedAt params shape (j + 6)
  kinds params shape j ks := KindsAt params shape (j + 6) ks
  unique _ _ _ _ _ h h' hw := kindsAt_unique h h' hw
  ne_nil _ _ j := kindsAt_nil (j + 6)

/-! ## The grammar -/

section Grammar

variable (T : FriTail) (P : Profile) (key : Wire.Key) (sys : System Goldilocks Digest)

/-- The opening shape of the shard whose chain begins with the rounds `hist`: the shape of the
header of the shard that round `2` names, in the preamble that round `0` encodes. -/
noncomputable def histShapeU (hist : List RawMsg) : ClaimShape :=
  match (decodePre P sys (hist.getD 0 [])).bind
      (fun pre => pre.headers[shardOf P sys (hist.getD 2 [])]?) with
  | none => []
  | some h => starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      h.active h.logDegrees

/-- The samples of round `j` of a shard with opening shape `shape`. -/
def schedAtU (params : FriParams) (shape : ClaimShape) : ℕ → List Bool
  | 0 | 1 | 2 | 3 => [true]
  | 4 => List.replicate (tensorCount params shape) true
  | j + 5 => T.sched params shape j

/-- The kinds of the message of round `j ≥ 1` of a shard with opening shape `shape`. -/
def KindsAtU (params : FriParams) (shape : ClaimShape) : ℕ → List (Fin 3) → Prop
  | 0, _ => False
  | 1, ks => ks = [1]
  | 2, ks => ∃ n, ks = 1 :: 0 :: 2 :: List.replicate n 1
  | 3, ks => ks = [2]
  | 4, ks => ks ≠ [] ∧ ks = List.replicate ks.length 1
  | j + 5, ks => T.kinds params shape j ks

/-- The messages the grammar admits after the rounds `hist`. -/
def ValidU (hist : List RawMsg) (m : RawMsg) : Prop :=
  if hist.length = 0 then
    ∃ pre, PreOk sys P.bounds.toBounds pre ∧ m = batchFirstMessage sys pre
  else KindsAtU T sys.fri (histShapeU P sys hist) hist.length (m.map obs3Kind)

open Classical in
/-- **The grammar of the batch verifier without stage-1 pinning**, with the opening rounds `T`. -/
noncomputable def unpinnedGrammarWith : Grammar where
  initBytes := (v6BatchInit key).input
  parse hist bytes :=
    if h : ∃ m, ValidU T P sys hist m ∧ obs3ListBytes m = bytes then some (Classical.choose h)
    else none
  sched L := match L.length with
    | 0 => []
    | j + 1 => schedAtU T sys.fri (histShapeU P sys L) j
  maxDigests := P.bounds.shards + 1

/-- **The grammar of the binary batch verifier without stage-1 pinning.** -/
noncomputable abbrev unpinnedGrammar : Grammar :=
  unpinnedGrammarWith binaryTail P key sys

theorem unpinnedGrammarWith_maxDigests :
    (unpinnedGrammarWith T P key sys).maxDigests = P.bounds.shards + 1 :=
  rfl

theorem unpinnedGrammarWith_initBytes_size : 32 ≤ (unpinnedGrammarWith T P key sys).initBytes.size :=
  pinnedGrammar_initBytes_size P key sys

theorem unpinnedGrammarWith_sched (ms : ℕ → RawMsg) (i : ℕ) :
    (unpinnedGrammarWith T P key sys).sched (histOf ms (i + 1)) =
      schedAtU T sys.fri (histShapeU P sys (histOf ms (i + 1))) i := by
  show (match (histOf ms (i + 1)).length with
    | 0 => []
    | j + 1 => schedAtU T sys.fri (histShapeU P sys (histOf ms (i + 1))) j) = _
  rw [length_histOf]

variable {T}

theorem kindsAtU_unique {params : FriParams} {shape : ClaimShape} {j : ℕ} {ks ks' : List (Fin 3)}
    (h : KindsAtU T params shape j ks) (h' : KindsAtU T params shape j ks')
    (hw : kindsWidth ks = kindsWidth ks') : ks = ks' := by
  rcases j with _ | _ | _ | _ | _ | j
  · exact h.elim
  · simp only [KindsAtU] at h h'
    rw [h, h']
  · simp only [KindsAtU] at h h'
    obtain ⟨n, rfl⟩ := h
    obtain ⟨n', rfl⟩ := h'
    simp only [kindsWidth_cons, kindsWidth_replicate, kindWidth_one, kindWidth_zero,
      kindWidth_two] at hw
    have : n = n' := by omega
    rw [this]
  · simp only [KindsAtU] at h h'
    rw [h, h']
  · simp only [KindsAtU] at h h'
    replace h := h.2
    replace h' := h'.2
    have hl : ks.length = ks'.length := by
      rw [h, h'] at hw
      simp only [kindsWidth_replicate, kindWidth_one] at hw
      omega
    rw [h, h', hl]
  · exact T.unique _ _ _ _ _ h h' hw

theorem kindsAtU_nil {params : FriParams} {shape : ClaimShape} :
    ∀ j, ¬ KindsAtU T params shape j []
  | 0, h => h
  | 1, h => by cases h
  | 2, h => by obtain ⟨n, hn⟩ := h; cases hn
  | 3, h => by cases h
  | 4, h => h.1 rfl
  | j + 5, h => T.ne_nil params shape j h

variable {P sys}

/-- **The admitted messages are determined by their bytes.** -/
theorem validU_unique {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N) (hNp : N < Goldilocks.order)
    {hist : List RawMsg} {m m' : RawMsg} (h : ValidU T P sys hist m) (h' : ValidU T P sys hist m')
    (e : obs3ListBytes m = obs3ListBytes m') : m = m' := by
  unfold ValidU at h h'
  split_ifs at h h' with h0
  · obtain ⟨pre, hpre, rfl⟩ := h
    obtain ⟨pre', hpre', rfl⟩ := h'
    rw [batchFirstMessage_bytes_injective hNp hN hpre hpre' e]
  · have hk := kindsAtU_unique h h' (by rw [← size_obs3ListBytes, ← size_obs3ListBytes, e])
    exact obs3ListBytes_injective hk e

open Classical in
theorem unpinnedGrammarWith_parse {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {hist : List RawMsg} {m : RawMsg} (h : ValidU T P sys hist m) :
    (unpinnedGrammarWith T P key sys).parse hist (obs3ListBytes m) = some m := by
  show (if h : ∃ m', ValidU T P sys hist m' ∧ obs3ListBytes m' = obs3ListBytes m then
    some (Classical.choose h) else none) = some m
  split
  · next hex =>
    exact congrArg some (validU_unique hN hNp (Classical.choose_spec hex).1 h
      (Classical.choose_spec hex).2)
  · next hex => exact absurd ⟨m, h, rfl⟩ hex

open Classical in
/-- A parsed message is admitted and has the parsed bytes. -/
theorem unpinnedGrammarWith_parse_spec {hist : List RawMsg} {b : ByteArray} {m : RawMsg}
    (h : (unpinnedGrammarWith T P key sys).parse hist b = some m) :
    ValidU T P sys hist m ∧ obs3ListBytes m = b := by
  change (if h : ∃ m', ValidU T P sys hist m' ∧ obs3ListBytes m' = b then
    some (Classical.choose h) else none) = some m at h
  split at h
  · next hex =>
    cases h
    exact Classical.choose_spec hex
  · cases h

/-- **A message is parsed from one byte string only.** -/
theorem unpinnedGrammarWith_parse_inj (hist : List RawMsg) (b b' : ByteArray) (m : RawMsg)
    (h : (unpinnedGrammarWith T P key sys).parse hist b = some m)
    (h' : (unpinnedGrammarWith T P key sys).parse hist b' = some m) : b = b' :=
  (unpinnedGrammarWith_parse_spec key h).2.symm.trans (unpinnedGrammarWith_parse_spec key h').2

/-- **No round after the first is empty.** -/
theorem unpinnedGrammarWith_parse_empty (hist : List RawMsg) (hne : hist ≠ []) :
    (unpinnedGrammarWith T P key sys).parse hist ByteArray.empty = none := by
  cases hp : (unpinnedGrammarWith T P key sys).parse hist ByteArray.empty with
  | none => rfl
  | some m =>
    exfalso
    obtain ⟨hv, hb⟩ := unpinnedGrammarWith_parse_spec key hp
    obtain rfl := eq_nil_of_obs3ListBytes_empty hb
    have hl : hist.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.mp h0)
    unfold ValidU at hv
    simp only [hl, ↓reduceIte, List.map_nil] at hv
    exact kindsAtU_nil _ hv

variable (T P sys) in
/-- The properties of the grammar the coupling of the transcript simulator reads
(`PinnedSim.coupling_of`). -/
theorem unpinnedGrammarWith_props :
    32 ≤ (unpinnedGrammarWith T P key sys).initBytes.size ∧
      (∀ hist b b' m, (unpinnedGrammarWith T P key sys).parse hist b = some m →
        (unpinnedGrammarWith T P key sys).parse hist b' = some m → b = b') ∧
      ∀ hist, hist ≠ [] → (unpinnedGrammarWith T P key sys).parse hist ByteArray.empty = none :=
  ⟨unpinnedGrammarWith_initBytes_size T P key sys, unpinnedGrammarWith_parse_inj key,
    unpinnedGrammarWith_parse_empty key⟩

end Grammar

end Cryptix.CertiFRI.P3.UnpinnedWalk
