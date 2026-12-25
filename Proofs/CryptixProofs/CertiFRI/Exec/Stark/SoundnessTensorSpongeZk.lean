import CryptixProofs.CertiFRI.Exec.Stark.ShardGoodZk
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorSponge

/-!
# Incremental-sponge soundness of one hiding shard

Hiding counterpart of `shard_goodTensorMultiSpongeJ_of_derive_verify`
(`Exec/Stark/SoundnessTensorSponge.lean`). A hiding shard is a chain of
`nextMsgTensorMultiZk` messages derived through the incremental sponge, followed by the salted
compiled verifier of its opening protocol (`verifyWithTensorZk`) run on the hash queries of the
oracle.

The good logs of the sponge oracle read every commitment of a chain message through
`spongeCommittedRow l`. A salted commitment is read through `unsaltCom sw (spongeCommittedRow l)`, so
the hiding state functions are applied to the chain with unsalted readings (`unsaltMsgs`):
`sdoomedTensorMultiJLZkU` is `sdoomedTensorMultiJLZk` on `unsaltMsgs sw msgs`, and has the same
round errors (`prob_not_goodLogTensorMultiSpongeJZkU_le`).

## Main definitions

* `unsaltMsgs`: a chain with its commitments read through `unsaltCom`.
* `sdoomedTensorMultiJLZkU`: the hiding state function on the chain with unsalted readings.
* `chainMsgsZk`: the messages of the Fiat–Shamir chain of a hiding shard against an oracle.
* `RunFactsZk`: what an accepted hiding check computes against the oracle.

## Main results

* `prob_not_goodLogTensorMultiSpongeJZkU_le`: a bad sponge log for `sdoomedTensorMultiJLZkU`
  has probability at most `N * εmax + 3 N ^ 2 / (2 |D|)`.
* `shard_goodTensorMultiSpongeJ_of_derive_verifyZk`: **a hiding shard derived through the
  sponge and accepted by the salted compiled verifier, in a good log, does not fail**, for any
  state function and failure with the plug point `GoodOfDoomedZk`, and its logical transcript is
  in the state of the good log (`ShardTranscript`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge projHashLog projHashFun
  outcome_projHashLog logCollision_projHashLog_iff committedRow_projHashLog)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
  {fslots slots width : ℕ}

/-! ## Unsalted readings of a chain -/

section Unsalt

variable (sw : ℕ)

/-- A chain with the commitments of every message read through `unsaltCom`. -/
def unsaltMsgs (msgs : List (IMsg F EF D K)) : List (IMsg F EF D K) :=
  msgs.map fun m => (m.1, unsaltCom sw m.2)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
@[simp] theorem length_unsaltMsgs (msgs : List (IMsg F EF D K)) :
    (unsaltMsgs sw msgs).length = msgs.length :=
  List.length_map _

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem unsaltMsgs_append (msgs : List (IMsg F EF D K)) (m : IMsg F EF D K) :
    unsaltMsgs sw (msgs ++ [m]) = unsaltMsgs sw msgs ++ [(m.1, unsaltCom sw m.2)] := by
  simp [unsaltMsgs]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem rawAt_unsaltMsgs (msgs : List (IMsg F EF D K)) (j : ℕ) :
    rawAt (unsaltMsgs sw msgs) j = rawAt msgs j := by
  simp only [rawAt, unsaltMsgs, List.getElem?_map]
  cases msgs[j]? <;> rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem comAt_unsaltMsgs (msgs : List (IMsg F EF D K)) (j : ℕ) :
    comAt (unsaltMsgs sw msgs) j = unsaltCom sw (comAt msgs j) := by
  simp only [comAt, unsaltMsgs, List.getElem?_map]
  cases msgs[j]? <;> rfl

end Unsalt

/-! ## The hiding state function on unsalted readings -/

section StateU

variable [DecidableEq F] [DecidableEq EF] (M : StarkModel F EF K) (sys : System F D)
  (prm : HidingParams) (hcap : 0 < sys.fri.maxLogArity) (sw : ℕ)

/-- **The hiding state function on a chain read through the sponge**: `sdoomedTensorMultiJLZk`
on the chain with unsalted readings. -/
def sdoomedTensorMultiJLZkU (V : Variant F EF D) (θ : ℝ) (B : Bounds)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedTensorMultiJLZk M sys prm hcap V θ B (unsaltMsgs sw msgs) chals

omit [DecidableEq F] [DecidableEq EF] in
/-- The empty transcript is in the hiding state. -/
theorem sdoomedTensorMultiJLZkU_nil (V : Variant F EF D) (θ : ℝ) (B : Bounds) :
    sdoomedTensorMultiJLZkU (fslots := fslots) (slots := slots) (width := width)
      M sys prm hcap sw V θ B [] [] :=
  sdoomedTensorMultiJLZk_nil

/-- **The probability of a bad log for the hiding state function on unsalted readings**: at most
`N * εmax + 3 N ^ 2 / (2 |D|)`, with the round errors of `fractionLE_sdoomedTensorMultiJLZk`. -/
theorem prob_not_goodLogTensorMultiSpongeJZkU_le [Fintype K] [Fintype D] [Nonempty D] (s₀ : D)
    (V : Variant F EF D) (θ : ℝ) (B : Bounds) (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJZk M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiJLZkU M sys prm hcap sw V θ B) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m => by
      have h := (fractionLE_sdoomedTensorMultiJLZk hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit
        hquery hwidth hpcs (msgs := unsaltMsgs sw msgs) (by rw [length_unsaltMsgs]; exact hlen)
        (m.1, unsaltCom sw m.2) hd).mono_right (hε (unsaltMsgs sw msgs).length)
      unfold sdoomedTensorMultiJLZkU
      simpa only [unsaltMsgs_append] using h)
    hc

end StateU

/-! ## One hiding shard against the sponge oracle -/

section ShardSpongeZk

variable [DecidableEq F] [DecidableEq EF] (s₀ : D) (M : StarkModel F EF K) (sys : System F D)
  (prm : HidingParams) (hcap : 0 < sys.fri.maxLogArity) (sw : ℕ)

/-- The messages of the Fiat–Shamir chain of a hiding shard against the oracle `fFS`. -/
noncomputable def chainMsgsZk (fFS : ∀ x, STAns F EF D K fslots slots width x)
    {InputProof CommitProof : Type} (proof : Proof F EF D InputProof CommitProof)
    (m0 mid : RawMsg F EF D) : ℕ → RawMsg F EF D :=
  fun j => nextMsgTensorMultiZk M sys prm proof m0 mid j
    (fsTranscriptA fFS (nextMsgTensorMultiZk M sys prm proof m0 mid) j)

/-- **What an accepted hiding check computes against the oracle `fFS`**, for the chain messages
`ms`, the lookup challenges `β, γ`, the lookup sum `acc`, and the model proof data `pf` of the
opening protocol: every committed column reaches the final height, the tensor cap, `zetaOkZk` and
`constraintsOkZk` at the challenges of the chain, the proof-of-work bits, base-field input rows,
and the model check of the salted compiled verifier. -/
structure RunFactsZk (fFS : ∀ x, STAns F EF D K fslots slots width x)
    {InputProof CommitProof : Type} (proof : Proof F EF D InputProof CommitProof)
    (ms : ℕ → RawMsg F EF D) (β γ acc : EF)
    (htwo : logMaxHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (pf : MultiProofZk K D (hidingShape sys M.extData.d prm proof.active proof.logDegrees).length
      sys.fri.numQueries) : Prop where
  /-- No committed column is shorter than the final height. -/
  final : ∀ m ∈ (hidingShape sys M.extData.d prm proof.active proof.logDegrees).flatten,
    sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup
  /-- The runtime tensor cap. -/
  cap : tensorNumChallenges (maxWidth (hidingShape sys M.extData.d prm proof.active
      proof.logDegrees)) +
    tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm proof.active proof.logDegrees)) ≤
    defaultTensorChallengeCap
  /-- `zetaOkZk` at the out-of-domain point of the chain. -/
  zeta : zetaOkZk sys proof (Function.surjInv M.surj (answer fFS ms 3).field) = true
  /-- `constraintsOkZk` at the challenges of the chain. -/
  cons : constraintsOkZk sys proof β γ acc (Function.surjInv M.surj (answer fFS ms 2).field)
    (Function.surjInv M.surj (answer fFS ms 3).field) = true
  /-- The proof-of-work bits of the folding rounds. -/
  powC : sys.fri.commitPowBits ≠ 0 → ∀ i < (scheduleOfShape sys.fri
      (hidingShape sys M.extData.d prm proof.active proof.logDegrees)).length,
    (answer fFS ms (5 + i)).bits 0 sys.fri.commitPowBits = 0
  /-- The proof-of-work bits of the query round. -/
  powQ : sys.fri.queryPowBits ≠ 0 →
    (answer fFS ms (5 + (scheduleOfShape sys.fri
      (hidingShape sys M.extData.d prm proof.active proof.logDegrees)).length)).bits 0
        sys.fri.queryPowBits = 0
  /-- The input rows of the model proof data are base-field rows. -/
  rows : ∀ b t, ∃ rows : Array (Array F), pf.inputRows b t = rows.map (·.map M.base.toModel)
  /-- The model check of the salted compiled verifier. -/
  model : modelChecksTensorMultiZk (modelParamsMulti M.toFieldModel sys.fri
      (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
      (scheduleOfShape sys.fri (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
      (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)) sw
    (maxWidth (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
    (maxOpeningsPerHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
    (tensorCoordMulti sys.fri (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
      (scheduleOfShape sys.fri (hidingShape sys M.extData.d prm proof.active proof.logDegrees)))
    (hasherOf fFS) pf
    (fun j => viewMulti M.toFieldModel sys.fri
      (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
      (scheduleOfShape sys.fri (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
      (messagesMulti sys.fri
        (scheduleOfShape sys.fri (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
        ((openingClaimsZk sys proof (Function.surjInv M.surj (answer fFS ms 3).field)).map
          (·.commitment))
        (claimPoints (openingClaimsZk sys proof (Function.surjInv M.surj (answer fFS ms 3).field)))
        (claimValues (openingClaimsZk sys proof (Function.surjInv M.surj (answer fFS ms 3).field)))
        proof.openingProof j))
    (tensorChalOfAns (maxWidth (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)) (answer fFS ms 4))
    (fun i => if i < (scheduleOfShape sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)).length then
      (answer fFS ms (5 + i)).field else 0)
    (fun k => (answer fFS ms (5 + (scheduleOfShape sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)).length)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
      (logMaxHeight sys.fri.logBlowup
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees))) = true

/-- **Incremental-sponge soundness of one hiding shard.** Given `GoodLogSponge` for a state
function `P` whose unsalted readings are in a state `Q` that rules out the shard failure `Fail`
(`GoodOfDoomedZk`), a `deriveSpongeA` outcome of the hiding chain, a later run of the salted
compiled verifier on the hash queries of the oracle, and the run facts of the hiding check at the
chain: the shard, with the commitments, accumulators and challenges of the proof, does not fail,
read through `unsaltCom sw (spongeCommittedRow l)`, and the logical transcript of the shard is in
state `P` (`ShardTranscript`). -/
theorem shard_goodTensorMultiSpongeJ_of_derive_verifyZk (V : Variant F EF D) (B : Bounds)
    {Q : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    {Fail : ShardView F EF D K → Compiled.Committed K D → Prop}
    (hgoodQ : GoodOfDoomedZk M sys prm hcap V B Q Fail) (hFail : FailCongrZk sys Fail)
    (hheightOk : sys.HeightOk)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → Q (unsaltMsgs sw msgs) chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    {InputProof CommitProof : Type} (proof : Proof F EF D InputProof CommitProof)
    (m0 mid : RawMsg F EF D) (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (htwo : logMaxHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    {l₀ l' l'' l₁ : Log (STAnsSponge F EF D K fslots slots width)}
    {sc : SpongeChain F EF D K fslots slots width}
    {t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((scheduleOfShape sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)).length + 2))}
    {b : Bool}
    (hder : Outcome (deriveSpongeA s₀ (nextMsgTensorMultiZk M sys prm proof m0 mid)
      (starkSpongeDigCap B) (4 + ((scheduleOfShape sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)).length + 2)))
      l₀ (some (sc, t)) l')
    (hl' : l' <+: l'')
    (pf : MultiProofZk K D (hidingShape sys M.extData.d prm proof.active proof.logDegrees).length
      sys.fri.numQueries)
    (hver : Outcome (mapHashToSponge (verifyWithTensorZk (M' := Empty) (C := fun _ => PUnit)
        (modelParamsMulti M.toFieldModel sys.fri
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)) sw
        (maxWidth (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
        (maxOpeningsPerHeight sys.fri.logBlowup
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
        (tensorCoordMulti sys.fri (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
          (scheduleOfShape sys.fri
            (hidingShape sys M.extData.d prm proof.active proof.logDegrees))) pf
        (fun j => viewMulti M.toFieldModel sys.fri
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
          (messagesMulti sys.fri
            (scheduleOfShape sys.fri
              (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
            ((openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
            (claimPoints (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
            (claimValues (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
            proof.openingProof j))
        (tensorChalOfAns (maxWidth (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
          (maxOpeningsPerHeight sys.fri.logBlowup
            (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
          (tAnsAt (chalsOf t) 4))
        (fun i => if i < (scheduleOfShape sys.fri
            (hidingShape sys M.extData.d prm proof.active proof.logDegrees)).length then
          tFieldAt (chalsOf t) (5 + i) else 0)
        (fun k => (tAnsAt (chalsOf t) (5 + (scheduleOfShape sys.fri
            (hidingShape sys M.extData.d prm proof.active proof.logDegrees)).length)).bits
          (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
          (logMaxHeight sys.fri.logBlowup
            (hidingShape sys M.extData.d prm proof.active proof.logDegrees))))) l'' b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensorMultiZk M sys prm proof m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm proof m0 mid) 2))]? =
        some hdr)
    (hactive : hdr.active = proof.active) (hstage1 : hdr.stage1Commit = proof.stage1Commit)
    (hlogs : hdr.logDegrees = proof.logDegrees)
    (hdig : proof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : shapeOkZk prm sys proof = true) (β γ acc : EF)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMultiZk M sys prm proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm proof m0 mid) j))
        0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMultiZk M sys prm proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm proof m0 mid) j))
        1).field)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hrf : RunFactsZk M sys prm hcap sw (spongeToFS s₀ f) proof
      (fun j => nextMsgTensorMultiZk M sys prm proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm proof m0 mid) j))
      β γ acc htwo pf) :
    ¬ Fail ⟨hdr, proof.stage2Commit, proof.quotientCommit, acc, proof.intermediateAccumulators,
        M.ext.toModel β, M.ext.toModel γ,
        (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMultiZk M sys prm proof m0 mid j
          (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm proof m0 mid) j))
          2).field,
        (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMultiZk M sys prm proof m0 mid j
          (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm proof m0 mid) j))
          3).field⟩
      (M.baseRows (unsaltCom sw (spongeCommittedRow l))) ∧
      ShardTranscript P m0 l (M.ext.toModel β) (M.ext.toModel γ) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hstage1 hlogs hacc
  subst hactive hstage1 hlogs
  set fFS := spongeToFS s₀ f
  set next := nextMsgTensorMultiZk (fslots := fslots) (slots := slots) (width := width)
    M sys prm proof m0 mid
  set ms := fun j => next j (fsTranscriptA fFS next j)
  let shape := hidingShape sys M.extData.d prm proof.active proof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let Pm := modelParamsMulti M.toFieldModel sys.fri shape arities
    (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  set rMax := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  have hP_rounds : Pm.rounds ≤ TwoAdicOps.twoAdicity (F := F) := Pm.rounds_le.trans htwo
  have hPa : Pm.rounds = arities.length := rfl
  have harl : arities.length = (scheduleOfShape sys.fri
      (hidingShape sys M.extData.d prm proof.active proof.logDegrees)).length := rfl
  have hr_le : deriveSpongeQueries (starkSpongeDigCap B) (4 + (arities.length + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  have hl'₁ : l' <+: l₁ := hl'.trans hver.prefix
  have hl'_l : l' <+: l := hl'₁.trans hl₁
  have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
    hf x y (dlookup_of_prefix hxy hl'_l)
  obtain ⟨hsup, hsc_le, htl_eq, _, hcol_sc⟩ :=
    outcome_deriveSpongeA (l_fin := l) (r := rMax) f hder hfl' hr_le
  have hdl := doomedL_of_goodLogSponge hgood hnil
    (hsc_le.trans hr_le) (hsup.of_prefix hl'_l)
  rw [hcol_sc] at hdl
  dsimp only at hdl
  set msgs : List (IMsg F EF D K) := t.msgs.map fun m =>
    (m, fun root => if root ∈ digestsIn m then spongeCommittedRow l root else fun _ _ _ => none)
  have hlen : msgs.length = 4 + (arities.length + 2) := by
    simp only [msgs, List.length_map, Transcript.length_msgs]; rfl
  have hraw : ∀ j < msgs.length, rawAt msgs j = ms j := fun j hj => by
    have hj' : j < 4 + (arities.length + 2) := hlen ▸ hj
    simp only [rawAt, msgs, List.getElem?_map]
    rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
    rfl
  have hcom : ∀ j < msgs.length, comAt msgs j =
      (fun root => if root ∈ digestsIn (ms j) then spongeCommittedRow l root
        else fun _ _ _ => none) :=
    fun j hj => by
      have hj' : j < 4 + (arities.length + 2) := hlen ▸ hj
      simp only [comAt, msgs, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
      rfl
  have hans : ∀ j < msgs.length, tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
    rw [htl_eq]
    exact tAnsAt_chalsOf_fsTranscriptA_S fFS next (hlen ▸ hj)
  have hfield : ∀ j < msgs.length, tFieldAt (chalsOf t) j = (answer fFS ms j).field :=
    fun j hj => congrArg UTensorAns.field (hans j hj)
  have hlast := tLastField_fsTranscriptA_S fFS next
  have hcol_h : ¬ LogCollision hashObs (projHashLog l) :=
    fun hc => not_logCollision_sponge_of_not_jointHit hgood.2 (logCollision_projHashLog_iff.mp hc)
  have hcom_proj : committedRow (projHashLog l) = spongeCommittedRow l := committedRow_projHashLog l
  have hcom_proj₁ : committedRow (projHashLog l₁) = spongeCommittedRow l₁ :=
    committedRow_projHashLog l₁
  have hpres := outcome_deriveSpongeA_merklePresent hder hr_le
  have e3 : rep M (tFieldAt (chalsOf t) 3) = Function.surjInv M.surj (answer fFS ms 3).field :=
    congrArg (rep M) (hfield 3 (by omega))
  have hulen : (unsaltMsgs sw msgs).length = 4 + (arities.length + 2) := by
    rw [length_unsaltMsgs]; exact hlen
  have hres := shard_goodTensorMultiJ_of_doomedLZk M sys prm hcap V B hgoodQ hFail hheightOk
    (projHashLog_prefix hl₁) hcol_h (projHashFun_of_dlookup hl₁ hf)
    (hasherOf_spongeToFS s₀ f).symm proof m0 mid hmid hdec hpre hhdr rfl htwo rfl hulen
    (fun j hj => by rw [rawAt_unsaltMsgs]; exact hraw j (by simpa using hj))
    (fun j hj => hans j (by simpa using hj)) (hP _ _ hdl)
    (fun root hroot => by
      rw [comAt_unsaltMsgs, hcom 0 (by omega), hcom_proj]
      have hmem : root ∈ digestsIn (ms 0) := hroot.elim (fun h => h ▸ hdig) (hdigFixed root)
      exact unsaltCom_congr (ite_eq_left hmem))
    (by
      rw [comAt_unsaltMsgs, hcom 2 (by omega), hcom_proj]
      have h2eq : ms 2 = .ext γ :: (mid ++ secondMessage proof) := by
        show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
          (mid ++ secondMessage proof) = _
        rw [hlast 1, hγ]; rfl
      have hmem : proof.stage2Commit ∈ digestsIn (ms 2) := by
        rw [h2eq, digestsIn_secondZk _ hmid proof]; exact List.mem_singleton_self _
      exact unsaltCom_congr (ite_eq_left hmem))
    (by
      rw [comAt_unsaltMsgs, hcom 3 (by omega), hcom_proj]
      have hmem : proof.quotientCommit ∈ digestsIn (ms 3) := by
        show proof.quotientCommit ∈ digestsIn [.digest proof.quotientCommit]
        simp [digestsIn]
      exact unsaltCom_congr (ite_eq_left hmem))
    (fun k hk => by
      have hj : 4 + (k + 1) < msgs.length := by omega
      have hms : ms (4 + (k + 1)) =
          messagesMulti sys.fri arities #[] #[] #[] proof.openingProof (k + 1) := by
        rw [show 4 + (k + 1) = 5 + k by omega, Nat.add_comm 5 k]; rfl
      have hmem_dig : proof.openingProof.commitPhaseCommits.getD k default ∈
          digestsIn (ms (4 + (k + 1))) := by
        rw [hms, messagesMulti, ite_eq_right (Nat.succ_ne_zero k),
          ite_eq_left (Nat.succ_le_of_lt hk), Nat.add_sub_cancel]
        simp [digestsIn]
      have hmem_msg : ms (4 + (k + 1)) ∈ t.msgs := by
        rw [htl_eq]
        exact List.mem_of_getElem? (getElem?_msgs_fsTranscriptA_S fFS next (hlen ▸ hj))
      have hp₁ : SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) rMax l₁
          (proof.openingProof.commitPhaseCommits.getD k default) :=
        (hpres _ hmem_msg _ hmem_dig).mono hl'₁.subset
      rw [comAt_unsaltMsgs, hcom _ hj, hcom_proj₁]
      exact unsaltCom_congr ((ite_eq_left hmem_dig).trans
        (spongeCommittedRow_eq_of_prefix hl₁ hgood.2 hp₁)))
    hshape β γ acc hβ hγ rfl e3 rfl
    (by
      show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
        (mid ++ secondMessage proof) = _
      rw [hlast 1, hγ]; rfl)
    rfl
    (by
      show List.map Observation.ext (claimValues (openingClaimsZk sys proof
        (rep M (tLastField (fsTranscriptA fFS next 4))))).toList = _
      rw [hlast 3, hfield 3 (by omega)])
    (fun j => by rw [Nat.add_comm 5 j]; rfl)
    hacc hrf.final hrf.cap (by rw [e3]; exact hrf.zeta) (by rw [e3]; exact hrf.cons)
    hrf.powC hrf.powQ pf hrf.rows
    (congrArg (tensorChalOfAns _ _) (hans 4 (by omega)))
    (fun i => ite_congr rfl (fun _ => hfield (5 + i) (by omega)) fun _ => rfl)
    (fun k => congrArg (fun u : UTensorAns K fslots slots width => u.bits _ _)
      (hans (5 + arities.length) (by omega)))
    (by rw [e3]; exact hrf.model)
    (outcome_projHashLog hver)
  obtain ⟨hv2, hv3, hva, hno⟩ := hres
  rw [hcom_proj] at hno
  have hβ' : β = rep M (tFieldAt (chalsOf t) 0) := by rw [hβ, hfield 0 (by omega)]; rfl
  have hγ' : γ = rep M (tFieldAt (chalsOf t) 1) := by rw [hγ, hfield 1 (by omega)]; rfl
  have e0 : tFieldAt (chalsOf t) 0 = M.ext.toModel β := by
    rw [hfield 0 (by omega), hβ]; exact (Function.surjInv_eq M.surj _).symm
  have e1 : tFieldAt (chalsOf t) 1 = M.ext.toModel γ := by
    rw [hfield 1 (by omega), hγ]; exact (Function.surjInv_eq M.surj _).symm
  have hview : tViewOf M (unsaltMsgs sw msgs) (chalsOf t)
      ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ =
      ⟨⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩, proof.stage2Commit,
        proof.quotientCommit, acc, proof.intermediateAccumulators, M.ext.toModel β,
        M.ext.toModel γ, (answer fFS ms 2).field, (answer fFS ms 3).field⟩ := by
    unfold tViewOf
    dsimp only
    rw [← hv2, ← hv3, ← hva, hacc, ← hβ', ← hγ', e0, e1, hfield 2 (by omega),
      hfield 3 (by omega)]
  refine ⟨by rw [← hview]; exact hno, msgs, chalsOf t, hdl, by omega, hraw 0 (by omega),
    hcom 0 (by omega), e0, e1⟩

end ShardSpongeZk

/-! ## One hiding shard with pruned salted openings -/

section PrunedZk

variable [DecidableEq F] [DecidableEq EF] {S : Type} (s₀ : D) (M : StarkModel F EF K)
  (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw) (hcap : 0 < sys.fri.maxLogArity)

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The messages of a hiding chain carry no more commitments than the digest caps of the sponge
chain. -/
theorem digestsIn_nextMsgTensorMultiZk_le (B : Bounds) {IP CP : Type}
    (proof : Proof F EF D IP CP) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (j : ℕ) (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) j) :
    (digestsIn (nextMsgTensorMultiZk M sys prm proof m0 mid j t)).length ≤
      starkSpongeDigCap B j := by
  match j with
  | 0 => exact hm0
  | 1 => simp [nextMsgTensorMultiZk, digestsIn, starkSpongeDigCap]
  | 2 =>
    have hnil := digestsIn_base_nil hmid
    simp only [digestsIn] at hnil
    simp [nextMsgTensorMultiZk, secondMessage, digestsIn, List.filterMap_append,
      List.filterMap_map, hnil, starkSpongeDigCap]
  | 3 => simp [nextMsgTensorMultiZk, digestsIn, starkSpongeDigCap]
  | 4 => simp [nextMsgTensorMultiZk, digestsIn, List.filterMap_map, starkSpongeDigCap]
  | k + 5 => exact digestsIn_messagesMulti_le_one sys.fri _ #[] #[] #[] proof.openingProof k

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- Restoring explicit paths does not change the chain of a hiding shard. -/
theorem nextMsgTensorMultiZk_withPathsZk
    (pproof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))) (inPaths comPaths : Array (Array (List D)))
    (m0 mid : RawMsg F EF D) :
    nextMsgTensorMultiZk (fslots := fslots) (slots := slots) (width := width) M sys prm
        (pproof.withPathsZk inPaths comPaths) m0 mid =
      nextMsgTensorMultiZk M sys prm pproof m0 mid := by
  funext j t
  rcases j with _ | _ | _ | _ | _ | _ <;> rfl

/-- **What unpruning an accepted hiding check with pruned salted openings gives**: the trace
domains exist in the field, the restoration of the salted paths on the hash queries of the
oracle returns explicit paths, and the run facts of the hiding check hold for the proof with
these paths, with the model proof data `modelProofMultiZk` at the query indices of the chain. -/
def UnpruneFactsZk (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (pproof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))) (m0 mid : RawMsg F EF D) (β γ acc : EF) : Prop :=
  ∃ (htwo : logMaxHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (inPaths comPaths : Array (Array (List D))),
    (mapHashToSponge (restoreShardPathsMultiHashMZk M sys prm ι hcap pproof htwo
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm pproof m0 mid)
        (4 + ((modelParamsMulti M.toFieldModel sys.fri
          (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees)
          (scheduleOfShape sys.fri
            (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).rounds + 2))))).run f =
        some (inPaths, comPaths) ∧
    RunFactsZk M sys prm hcap sw (spongeToFS s₀ f) (pproof.withPathsZk inPaths comPaths)
      (fun j => nextMsgTensorMultiZk M sys prm pproof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm pproof m0 mid) j))
      β γ acc htwo
      (modelProofMultiZk M.toFieldModel ι sys.fri
        (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees))
        id id (pproof.withPathsZk inPaths comPaths).openingProof
        (fun k => (tAnsAt (chalsOf (fsTranscriptA (spongeToFS s₀ f)
            (nextMsgTensorMultiZk M sys prm pproof m0 mid)
            (4 + ((modelParamsMulti M.toFieldModel sys.fri
              (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees)
              (scheduleOfShape sys.fri
                (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees))
              (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
              (scheduleOfShape_sum_le hcap)).rounds + 2))))
          (5 + (modelParamsMulti M.toFieldModel sys.fri
              (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees)
              (scheduleOfShape sys.fri
                (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees))
              (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
              (scheduleOfShape_sum_le hcap)).rounds)).bits
          (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
          (logMaxHeight sys.fri.logBlowup
            (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees))))

/-- **Incremental-sponge soundness of one hiding shard with pruned salted openings**: the
conclusion of `shard_goodTensorMultiSpongeJ_of_derive_verifyZk` for a run of
`shardCompTensorMultiPrunedSpongeZk`, given the unpruning facts of its accepted check; the trace
domains of the shard exist in the field. -/
theorem shard_goodTensorMultiPrunedSpongeJZk (V : Variant F EF D) (B : Bounds)
    {Q : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    {Fail : ShardView F EF D K → Compiled.Committed K D → Prop}
    (hgoodQ : GoodOfDoomedZk M sys prm hcap V B Q Fail) (hFail : FailCongrZk sys Fail)
    (hheightOk : sys.HeightOk)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → Q (unsaltMsgs sw msgs) chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B pproof m0 mid)
      l₀ b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensorMultiZk M sys prm pproof m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm pproof m0 mid) 2))]? =
        some hdr)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : shapeOkZk prm sys pproof = true) (β γ acc : EF)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMultiZk M sys prm pproof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm pproof m0 mid) j))
        0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMultiZk M sys prm pproof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm pproof m0 mid) j))
        1).field)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hunp : UnpruneFactsZk s₀ M sys prm ι hcap f pproof m0 mid β γ acc) :
    ¬ Fail ⟨hdr, pproof.stage2Commit, pproof.quotientCommit, acc,
        pproof.intermediateAccumulators, M.ext.toModel β, M.ext.toModel γ,
        (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMultiZk M sys prm pproof m0 mid j
          (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm pproof m0 mid) j))
          2).field,
        (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMultiZk M sys prm pproof m0 mid j
          (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm pproof m0 mid) j))
          3).field⟩
      (M.baseRows (unsaltCom sw (spongeCommittedRow l))) ∧
      logMaxHeight sys.fri.logBlowup
          (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      ShardTranscript P m0 l (M.ext.toModel β) (M.ext.toModel γ) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hrf⟩ := hunp
  have hnextEq := nextMsgTensorMultiZk_withPathsZk (fslots := fslots) (slots := slots)
    (width := width) M sys prm pproof inPaths comPaths m0 mid
  unfold shardCompTensorMultiPrunedSpongeZk at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f hder
      (fun x y hxy => hf x y (dlookup_of_prefix hxy hl₁))
      (fun j _ => digestsIn_nextMsgTensorMultiZk_le M sys prm B _ m0 mid hm0 hmid j _))
      False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hl'l : l' <+: l := hrestOut.prefix.trans (hver.prefix.trans hl₁)
    have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'l)
    have hfl'' : ∀ x y, l''.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy (hver.prefix.trans hl₁))
    obtain ⟨_, _, htl_eq, _, _⟩ :=
      outcome_deriveSpongeA (l_fin := l)
        (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) f hder hfl'
        (deriveSpongeQueries_mono _ (by
          have := (modelParamsMulti M.toFieldModel sys.fri
            (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees)
            (scheduleOfShape sys.fri
              (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).rounds_le.trans htwo
          omega))
    subst htl_eq
    have hoptEq : optR = some (inPaths, comPaths) :=
      (hrestOut.run_eq hfl'').symm.trans hrestRun
    subst hoptEq
    rw [← hnextEq] at hder hhdr hβ hγ
    have hres := shard_goodTensorMultiSpongeJ_of_derive_verifyZk s₀ M sys prm hcap sw V B hgoodQ
      hFail hheightOk hP hnil hgood hf (pproof.withPathsZk inPaths comPaths) m0 mid hmid htwo
      hder hrestOut.prefix _ hver hl₁ hdec hpre hhdr hactive hstage1 hlogs hdig hdigFixed
      hshape β γ acc hβ hγ hacc (by rw [hnextEq]; exact hrf)
    rw [hnextEq] at hres
    exact ⟨hres.1, htwo, hres.2⟩

end PrunedZk

end Cryptix.CertiFRI.Exec.Stark
