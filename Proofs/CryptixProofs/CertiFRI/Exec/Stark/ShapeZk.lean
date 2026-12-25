import Cryptix.CertiFRI.Stark.VerifierZk
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonBall

/-!
# The hiding proof shape: shape facts and the check at `ζ`

`Cryptix.CertiFRI.Stark.VerifierZk` checks proofs of the hiding (`v6-zk`) shape. This
file states what its shape check gives, relates its check at `ζ` to the
non-hiding one, and defines the events and bounds of the round of `ζ` for the
hiding shape.

## Contents

* `hidingShape`: the shape of the opening claims of a hiding proof.
  `claimShape_openingClaimsZk`: it is the shape of `openingClaimsZk` for a
  proof that passes `shapeOkZk`. `logMaxHeight_hidingShape_le`: its first
  domain is at most twice the largest supported trace, times the blowup.
* `ShapeZkFacts`, `shapeZkFacts_of_shapeOkZk`, `active_of_shapeOkZk`,
  `rowsOk_fixed_of_shapeOkZk`: the sizes and widths `shapeOkZk` enforces.
* `constraintsOkZk_of_not_usesAccMask`,
  `constraintsOk_hidingView_of_checkAfterChallengesTensorZk` and its
  multi-arity counterpart: **with one active circuit, an accepted hiding proof
  passes the non-hiding constraint check `constraintsOk` for the circuits of
  `System.hidingView`**, whose quotient has `2 * q_zk` chunks. The combined
  quotient is `∑ i < 2 q_zk, ζ ^ (i N) * c_i(ζ)`. This is a reduction of the
  check at `ζ` only: the opening claims of a hiding proof are not those of a
  non-hiding proof (every matrix has twice the trace height, while the
  successor of `ζ` is taken on the trace domain; there is a randomizer, and
  with several active circuits a boundary mask).
* `verifyTensorZk_spec`, `shardOkTensorZk_spec`, `verifyBatchTensorZk_spec`
  and multi-arity counterparts: what acceptance gives.
* `hidingMmcs_accepts`: an opening the hiding commitment scheme accepts is one
  the underlying scheme accepts, of the rows followed by their salts.
* `shardColsZk`, `ConstraintFailZk`, `AlphaFailZk`, `ZetaFailZk`,
  `zetaBoundZk`, `OffCosetsZk`, `cosetBoundZk`: the hiding counterparts of the
  events and bounds of `Exec/Stark/Shard.lean`, for a proof without boundary
  mask. `fractionLE_zetaFailZk`: the round of `ζ`, with error
  `zetaBoundZk / |K|`.
* `compPolyMasked`, `ZetaFailZkMasked`: the check at `ζ` with the boundary
  mask, which is not an instance of the non-hiding check: the lookup boundary
  term is injected on the first row, and it reads the decoded mask columns,
  which are polynomials of degree up to twice the smallest trace height, not
  constants.

## Why `ZetaFailZk` is the non-hiding identity on other columns

A hiding column is `T(X) = T₀(X) + (X ^ N - 1) b(X)`. It agrees with `T₀` on
the trace domain, so the constraints hold on the rows exactly when they hold
for `T₀`, and the folded constraints of the circuit are divisible by
`X ^ N - 1` exactly when they are for `T₀`. Only the degree changes: columns
have degree below `2 N`, and the quotient, reassembled from `2 q_zk` slices of
degree below `2 N`, has degree below `(2 q_zk + 1) N`. `Circuit.zetaDegree` of
the circuit of the hiding check, with column degree `2 N`, bounds the
difference.
-/

namespace Cryptix.CertiFRI.Exec.Stark

/-! ## The hiding shape -/

section ShapeZk

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri

variable {F EF D : Type}

/-- The shapes of the matrices of one commitment to the traces of a hiding
proof: one per active circuit, of twice the height of its trace. -/
def zkTraceShapes (act : List ℕ) (logDegrees : Array ℕ) (width : ℕ → ℕ) (numPoints : ℕ) :
    List MatrixShape :=
  act.zipIdx.map fun p => ⟨logDegrees.getD p.2 0 + 1, width p.1, numPoints⟩

/-- The shapes of the fixed traces of a hiding proof: as `fixedShapes`, each
of twice the height. -/
def zkFixedShapes (sys : System F D) (act : List ℕ) (logDegrees : Array ℕ) : List MatrixShape :=
  (List.range sys.circuits.size).filterMap fun ci =>
    if (sys.preprocessedIndices.getD ci none).isNone then none
    else
      match act.idxOf? ci with
      | some pos =>
        some ⟨logDegrees.getD pos 0 + 1, (sys.circuits.getD ci default).preprocessedWidth, 2⟩
      | none =>
        some ⟨Nat.log2 (sys.circuits.getD ci default).preprocessedHeight + 1,
          (sys.circuits.getD ci default).preprocessedWidth, 1⟩

/-- **The shape of the opening claims of a hiding proof**, for an extension of
degree `d`: the main traces; the lookup traces, then the boundary mask if more
than one circuit is active; the quotients, `2 * q_zk * d` columns each, then
the randomizer; then the fixed traces if the system has any. Every matrix has
twice the height of its trace. -/
def hidingShape (sys : System F D) (d : ℕ) (hp : HidingParams) (active : Array Bool)
    (logDegrees : Array ℕ) : ClaimShape :=
  [zkTraceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).mainWidth) 2,
    zkTraceShapes (activeIndices active) logDegrees
        (fun ci => (sys.circuits.getD ci default).stage2Width) 2
      ++ (if usesAccMask (activeIndices active).length then
          [⟨logDegrees.foldl min (logDegrees.getD 0 0) + 1,
            ((activeIndices active).length - 1) * d, 1⟩]
        else []),
    zkTraceShapes (activeIndices active) logDegrees
        (fun ci => (sys.circuits.getD ci default).zkSlices * d) 1
      ++ [⟨logDegrees.foldl max 0 + 1, hp.randomizerWidth, 1⟩]]
    ++ match sys.preprocessedCommit with
      | some _ => [zkFixedShapes sys (activeIndices active) logDegrees]
      | none => []

/-- What `shapeOkZk` says about the whole proof. -/
structure ShapeZkFacts [FieldOps F] [FieldOps EF] [ExtensionOps F EF]
    {InputProof CommitProof : Type} (hp : HidingParams) (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) : Prop where
  randomizerWidth : zkRandomizerWidthMin ≤ hp.randomizerWidth
  logBlowup : 1 ≤ sys.fri.logBlowup
  circuits_ne : sys.circuits.size ≠ 0
  active_size : proof.active.size = sys.circuits.size
  act_ne : activeIndices proof.active ≠ []
  logDegrees_size : proof.logDegrees.size = (activeIndices proof.active).length
  preprocessedOpened_size :
    proof.preprocessedOpened.size = (sys.preprocessedIndices.toList.filter Option.isSome).length
  stage1_size : proof.stage1Opened.size = (activeIndices proof.active).length
  stage2_size : proof.stage2Opened.size =
    (activeIndices proof.active).length + accMaskCount (activeIndices proof.active).length
  quotient_size : proof.quotientOpened.size = (activeIndices proof.active).length + 1
  accs_size : proof.intermediateAccumulators.size = (activeIndices proof.active).length
  randomizer : rowsOk (proof.quotientOpened.getD (activeIndices proof.active).length #[]) 1
    hp.randomizerWidth = true
  mask : usesAccMask (activeIndices proof.active).length = true →
    rowsOk (proof.stage2Opened.getD (activeIndices proof.active).length #[]) 1
      (((activeIndices proof.active).length - 1) * ExtensionOps.degree (F := F) (EF := EF)) = true

section Facts

variable [FieldOps F] [FieldOps EF] [ExtensionOps F EF] {InputProof CommitProof : Type}
  {hp : HidingParams} {sys : System F D} {proof : Proof F EF D InputProof CommitProof}

/-- **The sizes a hiding proof that passes `shapeOkZk` has**: one entry per
active circuit in every per-circuit array, one more matrix under the quotient
commitment, and one more under the lookup commitment when more than one circuit
is active. -/
theorem shapeZkFacts_of_shapeOkZk (h : shapeOkZk hp sys proof = true) :
    ShapeZkFacts hp sys proof := by
  simp only [shapeOkZk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    bne_iff_ne, Bool.not_eq_true', List.isEmpty_eq_false_iff, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hW, hB⟩, hC⟩, hA⟩, hE⟩, hL⟩, -⟩, hPo⟩, hS1⟩, hS2⟩, hQ⟩, hAcc⟩, -⟩, -⟩,
    hR⟩, hM⟩ := h
  refine ⟨hW, hB, hC, hA, hE, hL, hPo, hS1, hS2, hQ, hAcc, hR, fun hu => ?_⟩
  rcases hM with hM | hM
  · rw [hu] at hM
    cases hM
  · exact hM

/-- **What `shapeOkZk` says about an active circuit**: its log trace height is
between the floor and the largest supported one, its quotient degree fits the
blowup and the quotient domain, its fixed trace (if any) has its height, and
the rows opened for it have the widths of its matrices, with `2 * q_zk * d`
quotient values. -/
theorem active_of_shapeOkZk (h : shapeOkZk hp sys proof = true) {p : ℕ × ℕ}
    (hp' : p ∈ (activeIndices proof.active).zipIdx) :
    hp.minLogDegree ≤ proof.logDegrees.getD p.2 0
      ∧ proof.logDegrees.getD p.2 0 ≤ sys.maxLogDegree
      ∧ (sys.circuits.getD p.1 default).zkQuotientDegree ≤ 2 ^ sys.fri.logBlowup
      ∧ proof.logDegrees.getD p.2 0 + 1 + Nat.log2 (sys.circuits.getD p.1 default).zkQuotientDegree
          ≤ hp.maxLogQuotientDomain
      ∧ rowsOk (proof.stage1Opened.getD p.2 #[]) 2 (sys.circuits.getD p.1 default).mainWidth = true
      ∧ rowsOk (proof.stage2Opened.getD p.2 #[]) 2
          (sys.circuits.getD p.1 default).stage2Width = true
      ∧ rowsOk (proof.quotientOpened.getD p.2 #[]) 1
          ((sys.circuits.getD p.1 default).zkSlices * ExtensionOps.degree (F := F) (EF := EF))
          = true
      ∧ ((sys.preprocessedIndices.getD p.1 none).isNone = false →
          rowsOk (preprocessedRows sys proof p.1) 2
            (sys.circuits.getD p.1 default).preprocessedWidth = true) := by
  simp only [shapeOkZk, Bool.and_eq_true, List.all_eq_true] at h
  have hp'' := h.1.1.2 p hp'
  simp only [decide_eq_true_eq, Bool.or_eq_true] at hp''
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hp''
  refine ⟨h1, h2, h3, h4, h6, h7, h9, fun hn => ?_⟩
  rcases h8 with h8 | h8
  · rw [hn] at h8
    cases h8
  · exact h8

/-- What `shapeOkZk` says about the fixed trace of an inactive circuit: one
row of the width of the fixed trace. -/
theorem rowsOk_fixed_of_shapeOkZk (h : shapeOkZk hp sys proof = true) {ci : ℕ}
    (hci : ci < sys.circuits.size) (hact : ci ∉ activeIndices proof.active)
    (hn : (sys.preprocessedIndices.getD ci none).isNone = false) :
    rowsOk (preprocessedRows sys proof ci) 1
      (sys.circuits.getD ci default).preprocessedWidth = true := by
  simp only [shapeOkZk, Bool.and_eq_true, List.all_eq_true] at h
  have hc := h.1.1.1.2 ci (List.mem_range.mpr hci)
  simp only [Bool.or_eq_true] at hc
  rcases hc with (hc | hc) | hc
  · refine absurd ?_ hact
    simp only [activeIndices, List.mem_filter, List.mem_range]
    refine ⟨?_, hc⟩
    by_contra hlt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hc
    cases hc
  · rw [hn] at hc
    cases hc
  · exact hc

/-- An active position is below the number of active circuits. -/
theorem pos_lt_of_mem_zipIdx {act : List ℕ} {p : ℕ × ℕ} (hp' : p ∈ act.zipIdx) :
    p.2 < act.length := by
  have h := List.mem_zipIdx_iff_getElem?.mp hp'
  exact (List.getElem?_eq_some_iff.mp h).1

/-- An active circuit is a circuit of the bitmap. -/
theorem circuit_lt_of_mem_zipIdx {active : Array Bool} {p : ℕ × ℕ}
    (hp' : p ∈ (activeIndices active).zipIdx) : p.1 < active.size := by
  have hmem : p.1 ∈ activeIndices active :=
    List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp')
  simp only [activeIndices, List.mem_filter, List.mem_range] at hmem
  exact hmem.1

end Facts

/-! ## The check at `ζ` of a hiding proof -/

section Reduction

/-- The hiding view of an existing circuit of the system is the hiding view of
that circuit. -/
theorem getD_circuits_hidingView {sys : System F D} {ci : ℕ} (hci : ci < sys.circuits.size) :
    sys.hidingView.circuits.getD ci default = (sys.circuits.getD ci default).hidingView := by
  simp only [System.hidingView, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem hci, Option.map_some, Option.getD_some]

/-- The hiding view has as many circuits as the system. -/
theorem size_circuits_hidingView (sys : System F D) :
    sys.hidingView.circuits.size = sys.circuits.size :=
  Array.size_map ..

/-- The hiding view keeps the fixed traces of the system. -/
theorem preprocessedRows_hidingView {InputProof CommitProof : Type} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (ci : ℕ) :
    preprocessedRows sys.hidingView proof ci = preprocessedRows sys proof ci := rfl

/-- The circuit of the hiding check has the graph, the widths, the height and
the lookup group size of the circuit. -/
theorem hidingView_fields (c : Circuit F) :
    c.hidingView.graph = c.graph ∧ c.hidingView.mainWidth = c.mainWidth
      ∧ c.hidingView.stage2Width = c.stage2Width
      ∧ c.hidingView.preprocessedWidth = c.preprocessedWidth
      ∧ c.hidingView.preprocessedHeight = c.preprocessedHeight
      ∧ c.hidingView.lookupGroupSize = c.lookupGroupSize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem usesAccMask_eq_false_iff {n : ℕ} : usesAccMask n = false ↔ n ≤ 1 := by
  simp only [usesAccMask, decide_eq_false_iff_not, Nat.not_lt]

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D]

omit [Inhabited D] in
/-- **The check at `ζ` of a hiding proof with one active circuit is the check
at `ζ` of the non-hiding verifier**, for the circuits of `System.hidingView`:
the quotient is reassembled from `2 * q_zk` slices
(`Circuit.quotientDegree_hidingView`) and compared with the folded constraints
times the inverse of the vanishing polynomial of the trace domain. -/
theorem constraintsOkZk_of_not_usesAccMask {InputProof CommitProof : Type} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (beta gamma acc alpha zeta : EF)
    (hmask : usesAccMask (activeIndices proof.active).length = false) :
    constraintsOkZk sys proof beta gamma acc alpha zeta =
      constraintsOk sys.hidingView proof beta gamma acc alpha zeta := by
  simp only [constraintsOkZk, hmask, Bool.false_eq_true, ↓reduceIte]

/-- Under `shapeOkZk`, a proof with one active circuit has no boundary mask. -/
theorem not_usesAccMask_of_length_le_one {active : Array Bool}
    (h : (activeIndices active).length ≤ 1) : usesAccMask (activeIndices active).length = false :=
  usesAccMask_eq_false_iff.mpr h

/-- What an accepted check after the lookup challenges gives, for a hiding
proof: the out-of-domain point is usable, the opening proof is accepted
against the hiding claims, and the hiding constraint check passes. -/
theorem checkAfterChallengesTensorZk_spec {σ : Type} {inputMmcs : Mmcs F D}
    {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {sys : System F D}
    {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof} {s : σ} {beta gamma acc : EF}
    (h : checkAfterChallengesTensorZk inputMmcs friMmcs chal sys proof s beta gamma acc = true) :
    zetaOk proof (mainChallenges chal s proof).zeta = true
      ∧ verifyClaimsFromTensor inputMmcs friMmcs chal (mainChallenges chal s proof).state sys.fri
          (openingClaimsZk sys proof (mainChallenges chal s proof).zeta) proof.openingProof = true
      ∧ constraintsOkZk sys proof beta gamma acc (mainChallenges chal s proof).alpha
          (mainChallenges chal s proof).zeta = true := by
  simp only [checkAfterChallengesTensorZk, zetaOkZk, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.2, h.2⟩

/-- Multi-arity counterpart of `checkAfterChallengesTensorZk_spec`. -/
theorem checkAfterChallengesTensorMultiArityZk_spec {σ : Type} {inputMmcs : Mmcs F D}
    {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {sys : System F D}
    {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof} {s : σ} {beta gamma acc : EF}
    (h : checkAfterChallengesTensorMultiArityZk inputMmcs friMmcs chal sys proof s beta gamma acc
      = true) :
    zetaOk proof (mainChallenges chal s proof).zeta = true
      ∧ verifyClaimsFromTensorMultiArity inputMmcs friMmcs chal (mainChallenges chal s proof).state
          sys.fri (openingClaimsZk sys proof (mainChallenges chal s proof).zeta)
          proof.openingProof = true
      ∧ constraintsOkZk sys proof beta gamma acc (mainChallenges chal s proof).alpha
          (mainChallenges chal s proof).zeta = true := by
  simp only [checkAfterChallengesTensorMultiArityZk, zetaOkZk, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.2, h.2⟩

/-- **Reduction of the check at `ζ`.** An accepted hiding proof with one active
circuit passes the constraint check of the non-hiding verifier
(`constraintsOk`) for the circuits of `System.hidingView`, at the challenges
of its own transcript: the hiding check at `ζ` is the non-hiding one with the
combined quotient `∑ i < 2 q_zk, (ζ ^ N) ^ i * c_i(ζ)`. -/
theorem constraintsOk_hidingView_of_checkAfterChallengesTensorZk {σ : Type}
    {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {sys : System F D}
    {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof} {s : σ} {beta gamma acc : EF}
    (hone : (activeIndices proof.active).length ≤ 1)
    (h : checkAfterChallengesTensorZk inputMmcs friMmcs chal sys proof s beta gamma acc = true) :
    constraintsOk sys.hidingView proof beta gamma acc (mainChallenges chal s proof).alpha
      (mainChallenges chal s proof).zeta = true := by
  rw [← constraintsOkZk_of_not_usesAccMask _ _ _ _ _ _ _ (not_usesAccMask_of_length_le_one hone)]
  exact (checkAfterChallengesTensorZk_spec h).2.2

/-- Multi-arity counterpart of
`constraintsOk_hidingView_of_checkAfterChallengesTensorZk`. -/
theorem constraintsOk_hidingView_of_checkAfterChallengesTensorMultiArityZk {σ : Type}
    {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {sys : System F D}
    {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof} {s : σ} {beta gamma acc : EF}
    (hone : (activeIndices proof.active).length ≤ 1)
    (h : checkAfterChallengesTensorMultiArityZk inputMmcs friMmcs chal sys proof s beta gamma acc
      = true) :
    constraintsOk sys.hidingView proof beta gamma acc (mainChallenges chal s proof).alpha
      (mainChallenges chal s proof).zeta = true := by
  rw [← constraintsOkZk_of_not_usesAccMask _ _ _ _ _ _ _ (not_usesAccMask_of_length_le_one hone)]
  exact (checkAfterChallengesTensorMultiArityZk_spec h).2.2

/-- What an accepted single hiding proof gives: the shape, a zero residual,
nonzero claim denominators, and an accepted check after the lookup
challenges. -/
theorem verifyTensorZk_spec {σ : Type} {hp : HidingParams} {inputMmcs : Mmcs F D}
    {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ} {sys : System F D}
    {claims : Array (Array F)} {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (h : verifyTensorZk hp inputMmcs friMmcs chal init sys claims proof = true) :
    shapeOkZk hp sys proof = true ∧ (residual proof == 0) = true ∧
      let lc := lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))
      (claimsAccumulator lc.1 lc.2.1 claims).1 = true
        ∧ checkAfterChallengesTensorZk inputMmcs friMmcs chal sys proof lc.2.2 lc.1 lc.2.1
            (claimsAccumulator lc.1 lc.2.1 claims).2 = true := by
  simp only [verifyTensorZk, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- What an accepted shard of a hiding batch gives. -/
theorem shardOkTensorZk_spec [BEq D] {σ : Type} {hp : HidingParams} {inputMmcs : Mmcs F D}
    {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {sys : System F D} {s : σ}
    {beta gamma : EF} {shard : ℕ} {header : ShardHeader F D}
    {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (h : shardOkTensorZk hp inputMmcs friMmcs chal sys s beta gamma shard header proof = true) :
    shapeOkZk hp sys proof = true
      ∧ (claimsAccumulator beta gamma header.claims).1 = true
      ∧ checkAfterChallengesTensorZk inputMmcs friMmcs chal sys proof
          (chal.observe s (observeNat shard)) beta gamma
          (claimsAccumulator beta gamma header.claims).2 = true := by
  simp only [shardOkTensorZk, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.2.1, h.2.2⟩

end Reduction

/-! ## The shape of the hiding claims -/

section Claims

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- The claims about a matrix whose rows pass `rowsOk` for the number of its
opening points have the log-height, the width and the number of points of the
check. -/
theorem shape_matrixOpeningZk (k : ℕ) {points : List EF} {rows : Array (Array EF)} {w : ℕ}
    (hpts : points ≠ []) (h : rowsOk rows points.length w = true) :
    (⟨(matrixOpening k points rows).logDegree, claimedWidth (matrixOpening k points rows),
      (matrixOpening k points rows).points.size⟩ : MatrixShape) = ⟨k, w, points.length⟩ := by
  obtain ⟨rs⟩ := rows
  simp only [rowsOk, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨hsize, hall⟩ := h
  cases points with
  | nil => exact absurd rfl hpts
  | cons p ps =>
    cases rs with
    | nil => simp at hsize
    | cons r rs =>
      have hr : r.size = w := hall r (by simp)
      have hlen : rs.length = ps.length := by simpa using hsize
      simp [matrixOpening, claimedWidth, hr, hlen]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- The shapes of the claims about one commitment to the traces of a hiding
proof, each matrix of twice the trace height, opened at `n` points. -/
theorem map_shape_zkTraces (act : List ℕ) (logDegrees : Array ℕ)
    (opened : Array (Array (Array EF))) (points : ℕ → List EF) (width : ℕ → ℕ) (n : ℕ)
    (hpts : ∀ k, points k ≠ [] ∧ (points k).length = n)
    (h : ∀ p ∈ act.zipIdx, rowsOk (opened.getD p.2 #[]) n (width p.1) = true) :
    (act.zipIdx.map fun p =>
        matrixOpening (logDegrees.getD p.2 0 + 1) (points (logDegrees.getD p.2 0))
          (opened.getD p.2 #[])).map
      (fun m => (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape)) =
      zkTraceShapes act logDegrees width n := by
  rw [List.map_map, zkTraceShapes]
  refine List.map_congr_left fun p hp => ?_
  have hs := shape_matrixOpeningZk (logDegrees.getD p.2 0 + 1) (hpts (logDegrees.getD p.2 0)).1
    (rows := opened.getD p.2 #[]) (w := width p.1) (by rw [(hpts _).2]; exact h p hp)
  rw [(hpts _).2] at hs
  exact hs

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- A circuit found among the active circuits is at the position it is found
at. -/
theorem mem_zipIdx_of_idxOf?_zk {act : List ℕ} {ci pos : ℕ}
    (h : act.idxOf? ci = some pos) : (ci, pos) ∈ act.zipIdx := by
  obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp h
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hlt, heq]

/-- **The opening claims of a hiding proof that passes `shapeOkZk` have the
shape `hidingShape`.** -/
theorem claimShape_openingClaimsZk {InputProof CommitProof : Type} (hp : HidingParams)
    (sys : System F D) (proof : Proof F EF D InputProof CommitProof)
    (h : shapeOkZk hp sys proof = true) (ζ : EF) :
    claimShape (openingClaimsZk sys proof ζ) =
      hidingShape sys (ExtensionOps.degree (F := F) (EF := EF)) hp proof.active
        proof.logDegrees := by
  have hf := shapeZkFacts_of_shapeOkZk h
  have h1 := map_shape_zkTraces (activeIndices proof.active) proof.logDegrees proof.stage1Opened
    (fun k => [ζ, nextPoint (F := F) k ζ]) (fun ci => (sys.circuits.getD ci default).mainWidth) 2
    (fun _ => ⟨List.cons_ne_nil _ _, rfl⟩) fun p hp' => (active_of_shapeOkZk h hp').2.2.2.2.1
  have h2 := map_shape_zkTraces (activeIndices proof.active) proof.logDegrees proof.stage2Opened
    (fun k => [ζ, nextPoint (F := F) k ζ]) (fun ci => (sys.circuits.getD ci default).stage2Width)
    2 (fun _ => ⟨List.cons_ne_nil _ _, rfl⟩) fun p hp' => (active_of_shapeOkZk h hp').2.2.2.2.2.1
  have h3 := map_shape_zkTraces (activeIndices proof.active) proof.logDegrees proof.quotientOpened
    (fun _ => [ζ])
    (fun ci => (sys.circuits.getD ci default).zkSlices *
      ExtensionOps.degree (F := F) (EF := EF)) 1
    (fun _ => ⟨List.cons_ne_nil _ _, rfl⟩) fun p hp' =>
      (active_of_shapeOkZk h hp').2.2.2.2.2.2.1
  have hr := shape_matrixOpeningZk (maxLogTraceHeight proof + 1) (points := [ζ])
    (List.cons_ne_nil _ _) hf.randomizer
  have hmask : (if usesAccMask (activeIndices proof.active).length then
      #[matrixOpening (minLogTraceHeight proof + 1) [ζ]
        (proof.stage2Opened.getD (activeIndices proof.active).length #[])] else #[]).toList.map
        (fun m => (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape)) =
      (if usesAccMask (activeIndices proof.active).length then
        [⟨proof.logDegrees.foldl min (proof.logDegrees.getD 0 0) + 1,
          ((activeIndices proof.active).length - 1) * ExtensionOps.degree (F := F) (EF := EF),
          1⟩] else []) := by
    cases hu : usesAccMask (activeIndices proof.active).length with
    | false => rfl
    | true =>
      simp only [↓reduceIte, List.map_cons, List.map_nil]
      rw [shape_matrixOpeningZk _ (List.cons_ne_nil _ _) (hf.mask hu)]
      rfl
  have hr' : [ζ].length = 1 := rfl
  rw [hr'] at hr
  simp only [openingClaimsZk, claimShape, hidingShape, Array.toList_append, List.map_append,
    List.map_cons, List.map_nil]
  rw [h1, h2, h3, hmask, hr]
  congr 1
  cases sys.preprocessedCommit with
  | none => rfl
  | some c =>
    simp only [List.map_cons, List.map_nil, List.map_filterMap, zkFixedShapes]
    refine congrArg (fun x => [x]) (List.filterMap_congr rfl fun ci hci => ?_)
    by_cases hn : (sys.preprocessedIndices.getD ci none).isNone = true
    · rw [ite_eq_left hn, ite_eq_left hn]
      rfl
    · rw [ite_eq_right hn, ite_eq_right hn]
      rw [Bool.not_eq_true] at hn
      cases hidx : (activeIndices proof.active).idxOf? ci with
      | some pos =>
        exact congrArg some (shape_matrixOpeningZk _ (List.cons_ne_nil _ _)
          ((active_of_shapeOkZk h (mem_zipIdx_of_idxOf?_zk hidx)).2.2.2.2.2.2.2 hn))
      | none =>
        exact congrArg some (shape_matrixOpeningZk _ (List.cons_ne_nil _ _)
          (rowsOk_fixed_of_shapeOkZk h (List.mem_range.mp hci)
            (List.idxOf?_eq_none_iff.mp hidx) hn))

end Claims


/-! ## The height of the hiding claims -/

section Height

variable [FieldOps F] [FieldOps EF] [ExtensionOps F EF]

private theorem list_foldl_max_le {l : List ℕ} {N a : ℕ} (ha : a ≤ N) (h : ∀ x ∈ l, x ≤ N) :
    l.foldl max a ≤ N := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih =>
    rw [List.foldl_cons]
    exact ih (Nat.max_le.mpr ⟨ha, h b List.mem_cons_self⟩)
      fun x hx => h x (List.mem_cons_of_mem b hx)

private theorem list_foldl_min_le {l : List ℕ} {a : ℕ} : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl a
  | cons b l ih =>
    rw [List.foldl_cons]
    exact ih.trans (Nat.min_le_left a b)

private theorem list_foldr_max_le {l : List ℕ} {N : ℕ} (h : ∀ a ∈ l, a ≤ N) :
    l.foldr max 0 ≤ N := by
  induction l with
  | nil => exact Nat.zero_le N
  | cons b l ih =>
    rw [List.foldr_cons]
    exact Nat.max_le.mpr ⟨h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem b ha)⟩

/-- Every log trace height of a proof that passes `shapeOkZk` is at most the
largest the system supports. -/
theorem logDegrees_le_of_shapeOkZk {InputProof CommitProof : Type} {hp : HidingParams}
    {sys : System F D} {proof : Proof F EF D InputProof CommitProof}
    (h : shapeOkZk hp sys proof = true) {k : ℕ} (hk : k ∈ proof.logDegrees) :
    k ≤ sys.maxLogDegree := by
  have hf := shapeZkFacts_of_shapeOkZk h
  obtain ⟨i, hi⟩ := Array.getElem?_of_mem hk
  have hlt : i < proof.logDegrees.size := (Array.getElem?_eq_some_iff.mp hi).1
  rw [hf.logDegrees_size] at hlt
  have hmem : ((activeIndices proof.active)[i], i) ∈ (activeIndices proof.active).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hlt]
  have hb := (active_of_shapeOkZk h hmem).2.1
  rwa [Array.getD_eq_getD_getElem?, hi, Option.getD_some] at hb

/-- The largest log trace height of a proof that passes `shapeOkZk` is at most
the largest the system supports. -/
theorem maxLogTraceHeight_le_of_shapeOkZk {InputProof CommitProof : Type} {hp : HidingParams}
    {sys : System F D} {proof : Proof F EF D InputProof CommitProof}
    (h : shapeOkZk hp sys proof = true) : maxLogTraceHeight proof ≤ sys.maxLogDegree := by
  rw [maxLogTraceHeight, ← Array.foldl_toList]
  exact list_foldl_max_le (Nat.zero_le _) fun x hx =>
    logDegrees_le_of_shapeOkZk h (Array.mem_toList_iff.mp hx)

/-- The smallest log trace height of a proof that passes `shapeOkZk` is at most
the largest the system supports. -/
theorem minLogTraceHeight_le_of_shapeOkZk {InputProof CommitProof : Type} {hp : HidingParams}
    {sys : System F D} {proof : Proof F EF D InputProof CommitProof}
    (h : shapeOkZk hp sys proof = true) : minLogTraceHeight proof ≤ sys.maxLogDegree := by
  rw [minLogTraceHeight, ← Array.foldl_toList]
  refine list_foldl_min_le.trans ?_
  rw [Array.getD_eq_getD_getElem?]
  cases hz : proof.logDegrees[0]? with
  | none => exact Nat.zero_le _
  | some k => exact logDegrees_le_of_shapeOkZk h (Array.mem_of_getElem? hz)

/-- **The first domain of a hiding opening is at most twice the largest trace
the system supports, times the blowup**, for a proof that passes `shapeOkZk`
and a system none of whose fixed traces is taller than that trace. -/
theorem logMaxHeight_hidingShape_le {InputProof CommitProof : Type} {hp : HidingParams}
    {sys : System F D} {proof : Proof F EF D InputProof CommitProof}
    (hheight : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ sys.maxLogDegree)
    (h : shapeOkZk hp sys proof = true) (d : ℕ) :
    logMaxHeight sys.fri.logBlowup (hidingShape sys d hp proof.active proof.logDegrees) ≤
      sys.maxLogDegree + 1 + sys.fri.logBlowup := by
  have htr : ∀ (width : ℕ → ℕ) (n : ℕ),
      ∀ m ∈ zkTraceShapes (activeIndices proof.active) proof.logDegrees width n,
        m.logDegree ≤ sys.maxLogDegree + 1 := by
    intro width n m hm
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hm
    exact Nat.add_le_add_right (active_of_shapeOkZk h hp').2.1 1
  have hfix : ∀ m ∈ zkFixedShapes sys (activeIndices proof.active) proof.logDegrees,
      m.logDegree ≤ sys.maxLogDegree + 1 := by
    intro m hm
    obtain ⟨ci, -, hm⟩ := List.mem_filterMap.mp hm
    split at hm
    · cases hm
    · cases hidx : (activeIndices proof.active).idxOf? ci with
      | some pos =>
        rw [hidx, Option.some.injEq] at hm
        subst hm
        exact Nat.add_le_add_right
          (active_of_shapeOkZk h (mem_zipIdx_of_idxOf?_zk hidx)).2.1 1
      | none =>
        rw [hidx, Option.some.injEq] at hm
        subst hm
        exact Nat.add_le_add_right (hheight ci) 1
  have hmin : proof.logDegrees.foldl min (proof.logDegrees.getD 0 0) + 1 ≤
      sys.maxLogDegree + 1 :=
    Nat.add_le_add_right (minLogTraceHeight_le_of_shapeOkZk h) 1
  have hmax : proof.logDegrees.foldl max 0 + 1 ≤ sys.maxLogDegree + 1 :=
    Nat.add_le_add_right (maxLogTraceHeight_le_of_shapeOkZk h) 1
  refine list_foldr_max_le fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  refine Nat.add_le_add_right ?_ _
  obtain ⟨mats, hmats, hmem⟩ := List.mem_flatten.mp hm
  rw [hidingShape] at hmats
  rcases List.mem_append.mp hmats with hmats | hmats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmats
    rcases hmats with rfl | rfl | rfl
    · exact htr _ _ m hmem
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact htr _ _ m hmem
      · split at hmem
        · obtain rfl := List.mem_singleton.mp hmem
          exact hmin
        · cases hmem
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact htr _ _ m hmem
      · obtain rfl := List.mem_singleton.mp hmem
        exact hmax
  · cases hpc : sys.preprocessedCommit with
    | none =>
      rw [hpc] at hmats
      cases hmats
    | some c =>
      rw [hpc] at hmats
      obtain rfl := List.mem_singleton.mp hmats
      exact hfix m hmem

end Height

/-! ## The other entry points -/

section Specs

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D]

/-- Multi-arity counterpart of `verifyTensorZk_spec`. -/
theorem verifyTensorMultiArityZk_spec {σ : Type} {hp : HidingParams} {inputMmcs : Mmcs F D}
    {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ} {sys : System F D}
    {claims : Array (Array F)} {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (h : verifyTensorMultiArityZk hp inputMmcs friMmcs chal init sys claims proof = true) :
    shapeOkZk hp sys proof = true ∧ (residual proof == 0) = true ∧
      let lc := lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))
      (claimsAccumulator lc.1 lc.2.1 claims).1 = true
        ∧ checkAfterChallengesTensorMultiArityZk inputMmcs friMmcs chal sys proof lc.2.2 lc.1
            lc.2.1 (claimsAccumulator lc.1 lc.2.1 claims).2 = true := by
  simp only [verifyTensorMultiArityZk, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- Multi-arity counterpart of `shardOkTensorZk_spec`. -/
theorem shardOkTensorMultiArityZk_spec [BEq D] {σ : Type} {hp : HidingParams}
    {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {sys : System F D}
    {s : σ} {beta gamma : EF} {shard : ℕ} {header : ShardHeader F D}
    {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (h : shardOkTensorMultiArityZk hp inputMmcs friMmcs chal sys s beta gamma shard header proof
      = true) :
    shapeOkZk hp sys proof = true
      ∧ (claimsAccumulator beta gamma header.claims).1 = true
      ∧ checkAfterChallengesTensorMultiArityZk inputMmcs friMmcs chal sys proof
          (chal.observe s (observeNat shard)) beta gamma
          (claimsAccumulator beta gamma header.claims).2 = true := by
  simp only [shardOkTensorMultiArityZk, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.2.1, h.2.2⟩

/-- What an accepted hiding batch gives: every shard passes `shardOkTensorZk`
under the shared challenges, and the residuals and the batch's messages add up
to zero. -/
theorem verifyBatchTensorZk_spec [BEq D] {σ : Type} {hp : HidingParams} {inputMmcs : Mmcs F D}
    {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ} {sys : System F D}
    {batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (h : verifyBatchTensorZk hp inputMmcs friMmcs chal init sys batch = true) :
    let lc := lookupChallenges chal (chal.observeAll init (batchFirstMessage sys batch.preamble))
    let messages := messagesAccumulator lc.1 lc.2.1
      (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
    batch.preamble.headers.size ≠ 0 ∧ batch.preamble.headers.size = batch.proofs.size
      ∧ messages.1 = true
      ∧ (∀ x ∈ (batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx,
          shardOkTensorZk hp inputMmcs friMmcs chal sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2 = true)
      ∧ (batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0)
          = true := by
  simp only [verifyBatchTensorZk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩

end Specs

/-! ## The hiding commitment scheme -/

section Hiding

variable {T S : Type}

/-- **An opening the hiding scheme accepts is an opening the underlying scheme
accepts**, of the matrices followed by one salt matrix per height group, with
each query's rows extended by its salts (`saltRowsAt`). -/
theorem hidingMmcs_accepts {inner : Mmcs (T ⊕ S) D} {root : D} {dims : Array Dimensions}
    {indices : Array ℕ} {openedRows : Array (Array (Array T))}
    {proof : HidingMultiProof S inner.MultiProof}
    (h : (hidingMmcs inner).verifyMultiBatch root dims indices openedRows proof = true) :
    openedRows.size = indices.size ∧ (∀ rows ∈ openedRows, rows.size = dims.size) ∧
      ∃ extended, (indices.toList.zip openedRows.toList).mapM (fun (index, rows) =>
          (saltRowsAt dims.toList proof.salts indices index).map fun salts =>
            (rows.map (·.map Sum.inl)) ++ salts.toArray) = some extended
        ∧ inner.verifyMultiBatch root
            (dims ++ ((saltGroups dims.toList).map fun h =>
              ({ width := 1, logHeight := h } : Dimensions)).toArray)
            indices extended.toArray proof.pruned = true := by
  simp only [hidingMmcs, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨⟨hsize, hrows⟩, -⟩, -⟩, hm⟩ := h
  refine ⟨hsize, hrows, ?_⟩
  split at hm
  · exact ⟨_, ‹_›, hm⟩
  · exact absurd hm Bool.false_ne_true

end Hiding

end ShapeZk

/-! ## The check at `ζ` of a hiding proof, as polynomials

The columns of a hiding proof are decoded at twice their trace height
(`shardColsZk`), under the batches of `hidingShape`. With one active circuit
the check at `ζ` is the non-hiding one for the circuits of `System.hidingView`:
`CircZFail` with the quotient reassembled from `2 * q_zk` chunks
(`quotientPoly_hidingView`). The degree of the polynomial that check is about
is then bounded with columns of degree at most `2 ^ (k + 1)` (`zetaBoundZk`).

With more than one active circuit the lookup boundary term is injected on the
first row and reads the decoded boundary mask, a polynomial and not a constant
(`compPolyMasked`, `ZetaFailZkMasked`). That check is not an instance of
`CircZFail`. -/

section ZetaZk

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
  (com : Compiled.Committed K D) (prm : HidingParams)

/-- The columns of the active circuit `ci`, at position `pos` among the active
circuits of a hiding proof: the polynomials its committed columns decode to,
each committed at twice the trace height, under the batches of
`hidingShape`. -/
noncomputable def shardColsZk (active : Array Bool) (logDegrees : Array ℕ)
    (stage1 stage2 quot : D) (pos ci : ℕ) : Columns K where
  main := fun j => M.colPoly sys.fri.logBlowup θ com stage1
    (batchDims sys.fri.logBlowup ((hidingShape sys M.extData.d prm active logDegrees).getD 0 []))
    pos j (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup)
  stage2 := fun j => M.colPoly sys.fri.logBlowup θ com stage2
    (batchDims sys.fri.logBlowup ((hidingShape sys M.extData.d prm active logDegrees).getD 1 []))
    pos j (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup)
  quotient := fun j => M.colPoly sys.fri.logBlowup θ com quot
    (batchDims sys.fri.logBlowup ((hidingShape sys M.extData.d prm active logDegrees).getD 2 []))
    pos j (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup)
  pre := fun j =>
    match sys.preprocessedCommit with
    | some root => M.colPoly sys.fri.logBlowup θ com root
        (batchDims sys.fri.logBlowup ((hidingShape sys M.extData.d prm active logDegrees).getD 3 []))
        (fixedRank sys ci) j (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup)
    | none => 0

/-- Column `j` of the boundary mask of a hiding proof with more than one
active circuit: the matrix after the lookup traces, on twice the smallest trace
height. Mask `p` has its coordinates at columns `p * d` to `p * d + d - 1`. -/
noncomputable def maskColsZk (active : Array Bool) (logDegrees : Array ℕ) (stage2 : D)
    (j : ℕ) : K[X] :=
  M.colPoly sys.fri.logBlowup θ com stage2
    (batchDims sys.fri.logBlowup ((hidingShape sys M.extData.d prm active logDegrees).getD 1 []))
    (activeIndices active).length j
    (logDegrees.foldl min (logDegrees.getD 0 0) + 1 + sys.fri.logBlowup)

/-- **The hiding quotient identity fails for some active circuit**, for a
proof without boundary mask: for some active circuit `p`, with
`N = 2 ^ k` and the columns of `shardColsZk`,
`compPoly(ζ) ≠ (ζ ^ N - 1) * ∑ i < 2 q_zk, ζ ^ (i N) * c_i(ζ)`. -/
def ZetaFailZk (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D)
    (β γ acc0 : K) (accs : Array K) (α ζ : K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    CircZFail M sys.hidingView logDegrees β γ acc0 accs p
      (shardColsZk M sys θ com prm active logDegrees stage1 stage2 quot p.2 p.1) α ζ

/-- The constraints of some active circuit of a hiding proof, folded with `α`,
are not zero on some row of its trace domain. -/
def AlphaFailZk (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D)
    (β γ acc0 : K) (accs : Array K) (α : K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    CircAFail M sys.hidingView logDegrees β γ acc0 accs p
      (shardColsZk M sys θ com prm active logDegrees stage1 stage2 quot p.2 p.1) α

/-- Some constraint value of some active circuit of a hiding proof is not zero
on some row of its trace domain. -/
def ConstraintFailZk (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D)
    (β γ acc0 : K) (accs : Array K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    CircCFail M sys.hidingView logDegrees β γ acc0 accs p
      (shardColsZk M sys θ com prm active logDegrees stage1 stage2 quot p.2 p.1)

/-- The point `ζ` is off the cosets of a hiding proof: for every committed
matrix, of log degree `h = k + 1` for a trace of `2 ^ k` rows, neither `ζ` nor
its successor on the trace domain is a point of the coset the matrix is
committed on. -/
def OffCosetsZk (active : Array Bool) (logDegrees : Array ℕ) (ζ : K) : Prop :=
  ∀ m ∈ (hidingShape sys M.extData.d prm active logDegrees).flatten,
    ζ ∉ M.coset (m.logDegree + sys.fri.logBlowup) ∧
      ζ * M.gen (m.logDegree - 1) ∉ M.coset (m.logDegree + sys.fri.logBlowup)

/-- The columns of an active circuit of a hiding proof have degree at most
twice the height of its trace. -/
theorem degLE_shardColsZk (active : Array Bool) (logDegrees : Array ℕ)
    (stage1 stage2 quot : D) (pos ci : ℕ) :
    (shardColsZk M sys θ com prm active logDegrees stage1 stage2 quot pos ci).DegLE
      (2 ^ (logDegrees.getD pos 0 + 1)) := by
  have hcol : ∀ root dims mi col,
      (M.colPoly sys.fri.logBlowup θ com root dims mi col
        (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup)).natDegree ≤
        2 ^ (logDegrees.getD pos 0 + 1) := by
    intro root dims mi col
    have h := M.natDegree_colPoly_le sys.fri.logBlowup θ com root dims mi col
      (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup)
    rwa [Nat.add_sub_cancel] at h
  refine ⟨fun j => ?_, fun j => hcol _ _ _ _, fun j => hcol _ _ _ _, fun j => hcol _ _ _ _⟩
  rw [shardColsZk]
  split
  · exact hcol _ _ _ _
  · rw [natDegree_zero]
    exact Nat.zero_le _

end ZetaZk

section Bounds

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Polynomial

variable {F D : Type}

/-- The largest degree of the polynomial the check at `ζ` of a hiding proof
without boundary mask is about, over the circuits of the system and the
supported trace heights: `Circuit.zetaDegree` of the circuit of the hiding
check, for a trace of `2 ^ k` rows and columns of degree at most
`2 ^ (k + 1)`. -/
def zetaBoundZk (sys : System F D) : ℕ :=
  (sys.hidingView.circuits.toList.map fun c =>
    ((List.range (sys.maxLogDegree + 1)).map fun k => c.zetaDegree (2 ^ k) (2 ^ (k + 1))).foldr
      max 0).foldr max 0

/-- A bound on the number of points `ζ` that are not off the cosets of a hiding
proof: at most `4 * circuits + 2` matrices, each excluding at most two points
per point of its coset, and no coset larger than twice the largest supported
trace, times the blowup. -/
def cosetBoundZk (sys : System F D) : ℕ :=
  8 * (sys.circuits.size + 1) * 2 ^ (sys.maxLogDegree + 1 + sys.fri.logBlowup)

variable {K : Type} [Field K]

/-- The quotient of the hiding check is reassembled from `2 * q_zk` chunks. -/
theorem quotientPoly_hidingView (e : ℕ → K) (d n : ℕ) (c : Circuit F) (cols : Columns K) :
    quotientPoly e d n c.hidingView.quotientDegree cols = quotientPoly e d n c.zkSlices cols := by
  rw [Circuit.quotientDegree_hidingView]

end Bounds

section Fraction

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
  {com : Compiled.Committed K D} {prm : HidingParams}

/-- An entry of a list of numbers is at most their maximum. -/
private theorem le_foldr_maxZk {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

/-- **The out-of-domain point, for a hiding proof without boundary mask.** If
the folded constraints of some active circuit are not zero on some row, then
for all but a fraction `zetaBoundZk / |K|` of the points `ζ` the hiding
quotient identity fails for some active circuit. -/
theorem fractionLE_zetaFailZk [Fintype K] {active : Array Bool} {logDegrees : Array ℕ}
    {stage1 stage2 quot : D} {β γ acc0 : K} {accs : Array K} {α : K}
    (hact : active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, logDegrees.getD pos 0 ≤ sys.maxLogDegree)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (h : AlphaFailZk M sys θ com prm active logDegrees stage1 stage2 quot β γ acc0 accs α) :
    FractionLE
      (fun ζ : K =>
        ¬ ZetaFailZk M sys θ com prm active logDegrees stage1 stage2 quot β γ acc0 accs α ζ)
      (zetaBoundZk sys / Fintype.card K) := by
  obtain ⟨p, hp, r, -, hne⟩ := h
  have hk := hdeg p.2
  have hprim : IsPrimitiveRoot (M.gen (logDegrees.getD p.2 0)) (2 ^ logDegrees.getD p.2 0) :=
    M.generator _ (hk.trans htwo)
  have hact' : active.size ≤ sys.hidingView.circuits.size := by
    rw [size_circuits_hidingView]
    exact hact
  refine ((fractionLE_zeta (n := 2 ^ logDegrees.getD p.2 0) M.base.toModel M.extData.basis
    M.extData.d M.extData.table (sys.hidingView.circuits.getD p.1 default)
    (M.gen (logDegrees.getD p.2 0))
    (degLE_shardColsZk M sys θ com prm active logDegrees stage1 stage2 quot p.2 p.1)
    (shardPublics M β γ acc0 accs p.2)
    (deltaScaled M.extData.d (2 ^ logDegrees.getD p.2 0) (M.gen (logDegrees.getD p.2 0))
      (shardPublics M β γ acc0 accs p.2)) α
    ⟨M.gen (logDegrees.getD p.2 0) ^ r, ?_, ?_⟩).mono_left fun ζ hζ => ?_).mono_right ?_
  · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  · rw [eval_compPoly]
    exact hne
  · by_contra hfail
    exact hζ ⟨p, hp, hfail⟩
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact (le_foldr_maxZk (List.mem_map_of_mem
      (f := fun k => (sys.hidingView.circuits.getD p.1 default).zetaDegree (2 ^ k) (2 ^ (k + 1)))
      (List.mem_range.mpr (Nat.lt_succ_of_le hk)))).trans
      (le_foldr_maxZk (List.mem_map_of_mem
        (f := fun c : Circuit F =>
          ((List.range (sys.maxLogDegree + 1)).map fun k =>
            c.zetaDegree (2 ^ k) (2 ^ (k + 1))).foldr max 0)
        (getD_mem_circuitsJ hact' hp)))

end Fraction

/-! ## The check at `ζ` with the boundary mask -/

section Masked

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {F R : Type} [CommRing R]

/-- The constraint values of a circuit on a row, with the lookup boundary term
`delta` injected by the selector `sel` in place of the last-row selector of
the row. `constraintVals` is the case `sel = v.isLastRow`. -/
def constraintValsSel (ι : F → R) (d : ℕ) (table : Array R) (c : Circuit F) (v : RowValues R)
    (delta : Array R) (sel : R) : Array R :=
  (c.graph.zeros.map fun z => (sweep ι c.graph.nodes v).getD z 0)
    ++ logupValues d table c.graph.lookups (sweep ι c.graph.nodes v) v.stage2 v.stage2Next
      v.publics delta sel c.lookupGroupSize

variable {K : Type} [Field K]

/-- The lookup boundary term of the circuit at position `pos` of `n` with masked
intermediate sums, as polynomials, coordinate by coordinate: the difference of
the published sums leaving and entering the circuit, minus its mask column
`U_pos` unless it is the last, plus `U_{pos-1}` unless it is the first, divided
by `N = 2 ^ k`, the value of the first-row selector on the first row. -/
noncomputable def maskedDeltaPoly (d N : ℕ) (publics : Array K) (U : ℕ → K[X]) (pos n : ℕ) :
    Array K[X] :=
  Array.ofFn (n := d) fun j =>
    (C (publics.getD (3 * d + j.val) 0 - publics.getD (2 * d + j.val) 0)
      - (if pos + 1 < n then U (pos * d + j.val) else 0)
      + (if 0 < pos then U ((pos - 1) * d + j.val) else 0)) * C ((N : K)⁻¹)

/-- The folded constraints of a circuit with masked intermediate sums, as a
polynomial: the lookup boundary term is `maskedDeltaPoly`, injected by the
first-row selector. -/
noncomputable def compPolyMasked (ι : F → K) (d : ℕ) (T : Array K) (c : Circuit F) (n : ℕ)
    (g : K) (cols : Columns K) (publics : Array K) (delta : Array K[X]) (α : K) : K[X] :=
  foldAlpha (C α) (constraintValsSel (fun a => C (ι a)) d (T.map C) c
    (polyRow c n g cols publics) delta (polyRow c n g cols publics).isFirstRow)

variable {EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
  (com : Compiled.Committed K D) (prm : HidingParams)

/-- **The masked hiding quotient identity fails for some active circuit**: for
a hiding proof with more than one active circuit, for some active circuit `p`
at position `pos` of `n`, with `N = 2 ^ k`, the columns of `shardColsZk` and
the boundary mask `U` of `maskColsZk`,
`compPolyMasked(ζ) ≠ (ζ ^ N - 1) * ∑ i < 2 q_zk, ζ ^ (i N) * c_i(ζ)`. -/
def ZetaFailZkMasked (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D)
    (β γ acc0 : K) (accs : Array K) (α ζ : K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    (compPolyMasked M.base.toModel M.extData.d M.extData.table
        (sys.hidingView.circuits.getD p.1 default)
        (2 ^ logDegrees.getD p.2 0) (M.gen (logDegrees.getD p.2 0))
        (shardColsZk M sys θ com prm active logDegrees stage1 stage2 quot p.2 p.1)
        (shardPublics M β γ acc0 accs p.2)
        (maskedDeltaPoly M.extData.d (2 ^ logDegrees.getD p.2 0)
          (shardPublics M β γ acc0 accs p.2)
          (maskColsZk M sys θ com prm active logDegrees stage2) p.2
          (activeIndices active).length) α).eval ζ ≠
      (ζ ^ 2 ^ logDegrees.getD p.2 0 - 1) *
        (quotientPoly M.extData.basis M.extData.d (2 ^ logDegrees.getD p.2 0)
          (sys.circuits.getD p.1 default).zkSlices
          (shardColsZk M sys θ com prm active logDegrees stage1 stage2 quot p.2 p.1)).eval ζ

end Masked

end Cryptix.CertiFRI.Exec.Stark
