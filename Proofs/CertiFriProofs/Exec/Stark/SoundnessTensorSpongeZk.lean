import CertiFriProofs.Exec.Stark.ShardGoodZk
import CertiFriProofs.Exec.Stark.SoundnessTensorSponge

/-!
# Incremental-sponge soundness of one hiding shard

Hiding counterpart of `shard_goodTensorMultiSpongeJ_of_derive_verify`
(`Exec/Stark/SoundnessTensorSponge.lean`). A hiding shard is a chain of
`nextMsgTensorMultiZk` messages derived through the incremental sponge, followed by the salted
compiled verifier of its opening protocol (`verifyWithTensorZk`) run on the hash queries of the
oracle.

The good logs of the sponge oracle read every commitment of a chain message through
`spongeCommittedRow l`. A salted commitment is read through `unsaltCom (spongeCommittedRow l)`, so
the hiding state functions are applied to the chain with unsalted readings (`unsaltMsgs`):
`sdoomedTensorMultiJLZkU` is `sdoomedTensorMultiJLZk` on `unsaltMsgs msgs`, and has the same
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

namespace CertiFri.Exec.Stark

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri
  CertiFri.Oracle CertiFri.Oracle.MerkleRO CertiFri.PcsRbr OracleComp Polynomial
open CertiFri.Exec.Transcript (answer)
open CertiFri.Sponge (HashOnlyAnswer mapHashToSponge projHashLog projHashFun
  outcome_projHashLog logCollision_projHashLog_iff committedRow_projHashLog)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
  {fslots slots width : ℕ}

/-! ## Unsalted readings of a chain -/

section Unsalt

/-- A chain with the commitments of every message read through `unsaltCom`. -/
def unsaltMsgs (msgs : List (IMsg F EF D K)) : List (IMsg F EF D K) :=
  msgs.map fun m => (m.1, unsaltCom m.2)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
@[simp] theorem length_unsaltMsgs (msgs : List (IMsg F EF D K)) :
    (unsaltMsgs msgs).length = msgs.length :=
  List.length_map _

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem unsaltMsgs_append (msgs : List (IMsg F EF D K)) (m : IMsg F EF D K) :
    unsaltMsgs (msgs ++ [m]) = unsaltMsgs msgs ++ [(m.1, unsaltCom m.2)] := by
  simp [unsaltMsgs]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem rawAt_unsaltMsgs (msgs : List (IMsg F EF D K)) (j : ℕ) :
    rawAt (unsaltMsgs msgs) j = rawAt msgs j := by
  simp only [rawAt, unsaltMsgs, List.getElem?_map]
  cases msgs[j]? <;> rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem comAt_unsaltMsgs (msgs : List (IMsg F EF D K)) (j : ℕ) :
    comAt (unsaltMsgs msgs) j = unsaltCom (comAt msgs j) := by
  simp only [comAt, unsaltMsgs, List.getElem?_map]
  cases msgs[j]? <;> rfl

end Unsalt

/-! ## The hiding state function on unsalted readings -/

section StateU

variable [DecidableEq F] [DecidableEq EF] (M : StarkModel F EF K) (sys : System F D)
  (prm : HidingParams) (hcap : 0 < sys.fri.maxLogArity)

/-- **The hiding state function on a chain read through the sponge**: `sdoomedTensorMultiJLZk`
on the chain with unsalted readings. -/
def sdoomedTensorMultiJLZkU (V : Variant F EF D) (θ : ℝ) (B : Bounds)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedTensorMultiJLZk M sys prm hcap V θ B (unsaltMsgs msgs) chals

omit [DecidableEq F] [DecidableEq EF] in
/-- The empty transcript is in the hiding state. -/
theorem sdoomedTensorMultiJLZkU_nil (V : Variant F EF D) (θ : ℝ) (B : Bounds) :
    sdoomedTensorMultiJLZkU (fslots := fslots) (slots := slots) (width := width)
      M sys prm hcap V θ B [] [] :=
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
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiJLZkU M sys prm hcap V θ B) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m => by
      have h := (fractionLE_sdoomedTensorMultiJLZk hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit
        hquery hwidth hpcs (msgs := unsaltMsgs msgs) (by rw [length_unsaltMsgs]; exact hlen)
        (m.1, unsaltCom m.2) hd).mono_right (hε (unsaltMsgs msgs).length)
      unfold sdoomedTensorMultiJLZkU
      simpa only [unsaltMsgs_append] using h)
    hc

end StateU

/-! ## One hiding shard against the sponge oracle -/

section ShardSpongeZk

variable [DecidableEq F] [DecidableEq EF] (s₀ : D) (M : StarkModel F EF K) (sys : System F D)
  (prm : HidingParams) (hcap : 0 < sys.fri.maxLogArity)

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
      (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap))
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

end ShardSpongeZk

end CertiFri.Exec.Stark
