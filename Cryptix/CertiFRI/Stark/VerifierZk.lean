import Cryptix.CertiFRI.Stark.Verifier

/-!
# The multi-stark verifier for hiding (`v6-zk`) proofs

Port of the zero-knowledge branches (`is_zk`) of `System::verify_shape` and
`System::verify_after_challenges` (`src/verifier.rs`), of
`HidingSpillableTwoAdicFriPcs::verify` (`src/p3_adapter/spill_zk.rs`) and of
`verify_hiding_multi_batch` (`src/p3_adapter/zk.rs`) of the bundled
`multi-stark`. The transcript, the lookup challenges, the claims accumulator and
the batch protocol are those of `Cryptix.CertiFRI.Stark.Verifier` and are reused as
they are; what differs is the shape of a proof, the opening claims and the
check at `ζ`.

## The hiding proof shape

A hiding prover commits every witness column `T₀` of a trace of `N = 2 ^ k`
rows as `T(X) = T₀(X) + (X ^ N - 1) * b(X)` with a random `b` of degree below
`N`, so every committed polynomial has degree below `2 * N` and the commitment
scheme checks it at twice the trace height (`spill_zk.rs`, `verify`: each
domain is doubled before the opening is checked). The successor of `ζ` is still
taken on the trace domain of `N` rows. The quotient is split into
`2 * q_zk` slices of degree below `2 * N`, where
`q_zk = nextPowerOfTwo (max maxConstraintDegree 1)`
(`Circuit::quotient_degree_for(true)`), blinded by telescoping masks that
cancel in `∑ i, X ^ (i * N) * c_i(X)` (`shifted_quotient_slices_zk`). The
quotient commitment carries one more matrix, the `W_R` base-field columns of a
randomizer `R(X)` on the largest trace domain, opened at `ζ` and read by no
constraint: it only randomizes the batched opening. When more than one circuit
is active, the lookup commitment carries one more matrix, the boundary mask
`U` on the smallest trace domain, opened at `ζ`, whose first row holds the
masks `μ_p` added to the published intermediate lookup sums; the lookup
constraint of a circuit then injects the difference of its sums on the first
row instead of the last, corrected by the mask (`use_zk_acc_mask`).

Every Merkle leaf is hashed with a salt (`hidingMmcs`); the salts are
part of the opening proof and are not absorbed.

## Differences from multi-stark

As for `Cryptix.CertiFRI.Stark.Verifier`: openings are never omitted, a read outside an
array gives zero, and a failed check gives `false`. The size of a Merkle cap
is not checked (the commitment schemes here have a single root). The checks
the Rust verifier makes on the configuration (`W_R ≥ 4`, `logBlowup ≥ 1`,
`q_zk ≤ 2 ^ logBlowup`) are made by `shapeOkZk`.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.Fri

/-! ## Parameters -/

/-- The least width of the randomizer polynomial (`ZK_RANDOMIZER_WIDTH`). -/
def zkRandomizerWidthMin : Nat := 4

/-- The least admissible log trace height of a hiding proof
(`min_zk_log_degree`): `log₂ (nextPowerOfTwo (numQueries * 2 ^ a + 2 * d))`
with `a = max maxLogArity 1`, so that the openings of the query phase and the
`2 * d` base-field values at `ζ` and its successor leave the blinding
polynomial of every trace column underdetermined. -/
def minZkLogDegree (numQueries extDegree maxLogArity : Nat) : Nat :=
  Nat.log2 (numQueries * 2 ^ max maxLogArity 1 + 2 * extDegree).nextPowerOfTwo

/-- The parameters of the hiding configuration that the verifier reads. -/
structure HidingParams where
  /-- Number of base-field columns of the randomizer `R(X)`
  (`zk_randomizer_width`). -/
  randomizerWidth : Nat
  /-- Least log trace height of an active circuit (`min_log_degree`). -/
  minLogDegree : Nat
  /-- Largest log size of the domain the quotient is computed on
  (`max_log_quotient_domain`; the two-adicity of the field in `v6-zk`). -/
  maxLogQuotientDomain : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The hiding parameters of `GoldilocksV6ZkConfig::new` for opening
parameters `fri`, an extension of degree `d`, a field of two-adicity
`twoAdicity` and a randomizer of `randomizerWidth` columns. -/
def HidingParams.ofFri (fri : FriParams) (d twoAdicity : Nat)
    (randomizerWidth : Nat := zkRandomizerWidthMin) : HidingParams where
  randomizerWidth := randomizerWidth
  minLogDegree := minZkLogDegree fri.numQueries d fri.maxLogArity
  maxLogQuotientDomain := twoAdicity

/-! ## The quotient of a hiding proof -/

section Quotient

variable {F D : Type}

/-- The quotient degree of a circuit in a hiding proof
(`Circuit::quotient_degree_for(true)`): the least power of two that is at least
`max(maxConstraintDegree, 1)`. -/
def Circuit.zkQuotientDegree (c : Circuit F) : Nat :=
  (max c.maxConstraintDegree 1).nextPowerOfTwo

/-- The number of quotient slices of a circuit in a hiding proof. -/
def Circuit.zkSlices (c : Circuit F) : Nat :=
  2 * c.zkQuotientDegree

/-- The circuit as the check at `ζ` of a hiding proof sees it: the same graph,
traces and lookups, with `zkSlices` quotient chunks. Only
`maxConstraintDegree` changes, and only `Circuit.quotientDegree` reads it. -/
def Circuit.hidingView (c : Circuit F) : Circuit F :=
  { c with maxConstraintDegree := c.zkSlices + 1 }

theorem Circuit.zkQuotientDegree_isPowerOfTwo (c : Circuit F) :
    c.zkQuotientDegree.isPowerOfTwo :=
  Nat.isPowerOfTwo_nextPowerOfTwo _

theorem Circuit.zkQuotientDegree_pos (c : Circuit F) : 0 < c.zkQuotientDegree :=
  Nat.pos_of_isPowerOfTwo c.zkQuotientDegree_isPowerOfTwo

/-- The circuit of the hiding check has `2 * q_zk` quotient chunks. -/
theorem Circuit.quotientDegree_hidingView (c : Circuit F) :
    c.hidingView.quotientDegree = c.zkSlices := by
  have hq := c.zkQuotientDegree_pos
  have hpow : (2 * c.zkQuotientDegree).isPowerOfTwo := by
    have h := Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo c.zkQuotientDegree_isPowerOfTwo
    rwa [Nat.mul_comm] at h
  have hsub : max (2 * c.zkQuotientDegree + 1) 2 - 1 = 2 * c.zkQuotientDegree := by omega
  show (max (2 * c.zkQuotientDegree + 1) 2 - 1).nextPowerOfTwo = 2 * c.zkQuotientDegree
  rw [hsub, Nat.nextPowerOfTwo_eq_self hpow]

/-- The system whose circuits are those of `sys` seen by the hiding check. -/
def System.hidingView (sys : System F D) : System F D :=
  { sys with circuits := sys.circuits.map Circuit.hidingView }

end Quotient

/-! ## The shape of a hiding proof -/

section Shape

variable {F EF D InputProof CommitProof : Type}

/-- Whether a proof with `n` active circuits carries the boundary mask of the
intermediate lookup sums (`use_zk_acc_mask`): exactly when `n > 1`. -/
def usesAccMask (n : Nat) : Bool := decide (1 < n)

/-- The number of extra matrices under the lookup commitment. -/
def accMaskCount (n : Nat) : Nat := if usesAccMask n then 1 else 0

/-- **The proof has the hiding shape** (`verify_shape` with `is_zk`). As
`shapeOk`, except that:

* the configuration has `W_R ≥ 4` and `logBlowup ≥ 1`;
* every active circuit has `minLogDegree ≤ k`, `q_zk ≤ 2 ^ logBlowup` and
  `k + 1 + log₂ q_zk ≤ maxLogQuotientDomain`, in place of
  `k + log₂ q ≤ maxLogDegree`;
* the quotient row of an active circuit has `2 * q_zk` slices;
* after the quotients there is the randomizer: one row of `W_R` values;
* with more than one active circuit, after the lookup traces there is the
  boundary mask: one row of `(n - 1) * d` values. -/
def shapeOkZk [FieldOps F] [FieldOps EF] [ExtensionOps F EF] (hp : HidingParams)
    (sys : System F D) (proof : Proof F EF D InputProof CommitProof) : Bool :=
  let d := ExtensionOps.degree (F := F) (EF := EF)
  let act := activeIndices proof.active
  let n := act.length
  let numPreprocessed := (sys.preprocessedIndices.toList.filter Option.isSome).length
  decide (zkRandomizerWidthMin ≤ hp.randomizerWidth)
    && decide (1 ≤ sys.fri.logBlowup)
    && sys.circuits.size != 0
    && proof.active.size == sys.circuits.size
    && !act.isEmpty
    && proof.logDegrees.size == n
    && sys.preprocessedCommit.isNone == (numPreprocessed == 0)
    && proof.preprocessedOpened.size == numPreprocessed
    && proof.stage1Opened.size == n
    && proof.stage2Opened.size == n + accMaskCount n
    && proof.quotientOpened.size == n + 1
    && proof.intermediateAccumulators.size == n
    && (List.range sys.circuits.size).all (fun ci =>
      proof.active.getD ci false || (sys.preprocessedIndices.getD ci none).isNone
        || rowsOk (preprocessedRows sys proof ci) 1 (sys.circuits.getD ci default).preprocessedWidth)
    && act.zipIdx.all (fun (ci, pos) =>
      let c := sys.circuits.getD ci default
      let k := proof.logDegrees.getD pos 0
      decide (hp.minLogDegree ≤ k)
        && decide (k ≤ sys.maxLogDegree)
        && decide (c.zkQuotientDegree ≤ 2 ^ sys.fri.logBlowup)
        && decide (k + 1 + Nat.log2 c.zkQuotientDegree ≤ hp.maxLogQuotientDomain)
        && (c.preprocessedHeight == 0 || 2 ^ k == c.preprocessedHeight)
        && rowsOk (proof.stage1Opened.getD pos #[]) 2 c.mainWidth
        && rowsOk (proof.stage2Opened.getD pos #[]) 2 c.stage2Width
        && ((sys.preprocessedIndices.getD ci none).isNone
          || rowsOk (preprocessedRows sys proof ci) 2 c.preprocessedWidth)
        && rowsOk (proof.quotientOpened.getD pos #[]) 1 (c.zkSlices * d))
    && rowsOk (proof.quotientOpened.getD n #[]) 1 hp.randomizerWidth
    && (!usesAccMask n || rowsOk (proof.stage2Opened.getD n #[]) 1 ((n - 1) * d))

end Shape

/-! ## The opening claims of a hiding proof -/

section Openings

variable {F EF D InputProof CommitProof : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
  [ExtensionOps F EF]

/-- The smallest log trace height of a proof; zero if it has none. -/
def minLogTraceHeight (proof : Proof F EF D InputProof CommitProof) : Nat :=
  proof.logDegrees.foldl min (proof.logDegrees.getD 0 0)

/-- The largest log trace height of a proof; zero if it has none. -/
def maxLogTraceHeight (proof : Proof F EF D InputProof CommitProof) : Nat :=
  proof.logDegrees.foldl max 0

/-- **The claims the hiding opening proof is checked against**: those of
`openingClaims`, with every committed polynomial of degree below twice its
trace height (`HidingSpillableTwoAdicFriPcs::verify` doubles each domain),
the boundary mask appended to the lookup commitment when more than one circuit
is active (on the smallest trace domain, at `ζ`), and the randomizer appended
to the quotient commitment (on the largest trace domain, at `ζ`). The
successor of `ζ` is taken on the trace domain, of `2 ^ k` rows. -/
def openingClaimsZk (sys : System F D) (proof : Proof F EF D InputProof CommitProof)
    (zeta : EF) : Array (CommitmentOpening EF D) :=
  let act := activeIndices proof.active
  let n := act.length
  let twoPoints (k : Nat) : List EF := [zeta, nextPoint (F := F) k zeta]
  let traces (opened : Array (Array (Array EF))) (points : Nat → List EF) :
      Array (MatrixOpening EF) :=
    (act.zipIdx.map fun (_, pos) =>
      let k := proof.logDegrees.getD pos 0
      matrixOpening (k + 1) (points k) (opened.getD pos #[])).toArray
  let fixed : Array (MatrixOpening EF) :=
    ((List.range sys.circuits.size).filterMap fun ci =>
      if (sys.preprocessedIndices.getD ci none).isNone then none
      else
        let rows := preprocessedRows sys proof ci
        match act.idxOf? ci with
        | some pos =>
          let k := proof.logDegrees.getD pos 0
          some (matrixOpening (k + 1) (twoPoints k) rows)
        | none =>
          some (matrixOpening (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight + 1)
            [zeta] rows)).toArray
  let mask : Array (MatrixOpening EF) :=
    if usesAccMask n then
      #[matrixOpening (minLogTraceHeight proof + 1) [zeta] (proof.stage2Opened.getD n #[])]
    else #[]
  let randomizer : Array (MatrixOpening EF) :=
    #[matrixOpening (maxLogTraceHeight proof + 1) [zeta] (proof.quotientOpened.getD n #[])]
  #[{ commitment := proof.stage1Commit, matrices := traces proof.stage1Opened twoPoints },
    { commitment := proof.stage2Commit, matrices := traces proof.stage2Opened twoPoints ++ mask },
    { commitment := proof.quotientCommit,
      matrices := traces proof.quotientOpened (fun _ => [zeta]) ++ randomizer }]
    ++ match sys.preprocessedCommit with
      | some c => #[{ commitment := c, matrices := fixed }]
      | none => #[]

end Openings

/-! ## The check at `ζ` of a hiding proof -/

section Constraints

variable {F EF : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]

/-- The lookup boundary term of the circuit at position `pos` of `n` when the
intermediate sums are masked, coordinate by coordinate: the difference of the
published sums leaving and entering the circuit, minus the circuit's mask
`U_pos(ζ)` unless it is the last, plus the previous circuit's mask
`U_{pos-1}(ζ)` unless it is the first, divided by `2 ^ k`, the value of the
first-row selector on the first row. `maskRow` is the boundary mask opened at
`ζ`; mask `p` is at positions `p * d` to `p * d + d - 1`. -/
def maskedDeltaScaled (k : Nat) (publics maskRow : Array EF) (pos n : Nat) : Array EF :=
  let d := ExtensionOps.degree (F := F) (EF := EF)
  let norm : EF := ExtensionOps.embed (fieldOfNat (F := F) (2 ^ k))⁻¹
  Array.ofFn (n := d) fun j =>
    let v := publics.getD (3 * d + j.val) 0 - publics.getD (2 * d + j.val) 0
    let v := if pos + 1 < n then v - maskRow.getD (pos * d + j.val) 0 else v
    let v := if 0 < pos then v + maskRow.getD ((pos - 1) * d + j.val) 0 else v
    v * norm

/-- **The constraint check of one circuit of a proof with masked intermediate
sums**, the circuit at position `pos` of `n`. As `circuitOk`, except that the
lookup boundary term is injected with the first-row selector and is
`maskedDeltaScaled`. -/
def circuitOkMasked (c : Circuit F) (k : Nat) (beta gamma acc nextAcc alpha zeta : EF)
    (maskRow : Array EF) (pos n : Nat)
    (preprocessed main stage2 : Array (Array EF)) (quotientRow : Array EF) : Bool :=
  let sels := selectorsAt (F := F) k zeta
  let publics := lookupPublics (F := F) beta gamma acc nextAcc
  let view : RowValues EF :=
    { preprocessed := preprocessed.getD 0 #[]
      preprocessedNext := preprocessed.getD 1 #[]
      main := main.getD 0 #[]
      mainNext := main.getD 1 #[]
      stage2 := stage2.getD 0 #[]
      stage2Next := stage2.getD 1 #[]
      publics := publics
      isFirstRow := sels.isFirstRow
      isLastRow := sels.isLastRow
      isTransition := sels.isTransition }
  let buf := c.graph.sweep view
  let values := c.graph.constraintValues buf
    ++ logupConstraintValues F c.graph.lookups buf view.stage2 view.stage2Next publics
      (maskedDeltaScaled (F := F) k publics maskRow pos n) sels.isFirstRow c.lookupGroupSize
  let composition := values.foldl (fun folded v => folded * alpha + v) 0
  composition * sels.invVanishing
    == quotientValue (F := F) c.quotientDegree (fieldPowTwo zeta k) quotientRow

variable {D : Type} [Inhabited D]

/-- **The constraint checks of a hiding proof** (`verify_after_challenges`
with `is_zk`). With one active circuit this is `constraintsOk` on the circuits
of the hiding check (`System.hidingView`): the quotient is reassembled from
`2 * q_zk` slices, `∑ i < 2 q_zk, (ζ ^ N) ^ i * c_i(ζ)`. With more than one,
every circuit is checked with `circuitOkMasked` against the boundary mask. -/
def constraintsOkZk {InputProof CommitProof : Type} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (beta gamma acc alpha zeta : EF) : Bool :=
  let act := activeIndices proof.active
  let n := act.length
  if usesAccMask n then
    let hsys := sys.hidingView
    let maskRow := (proof.stage2Opened.getD n #[]).getD 0 #[]
    act.zipIdx.all fun (ci, pos) =>
      circuitOkMasked (hsys.circuits.getD ci default) (proof.logDegrees.getD pos 0) beta gamma
        (if pos = 0 then acc else proof.intermediateAccumulators.getD (pos - 1) 0)
        (proof.intermediateAccumulators.getD pos 0) alpha zeta maskRow pos n
        (preprocessedRows hsys proof ci) (proof.stage1Opened.getD pos #[])
        (proof.stage2Opened.getD pos #[]) ((proof.quotientOpened.getD pos #[]).getD 0 #[])
  else
    constraintsOk sys.hidingView proof beta gamma acc alpha zeta

/-- The out-of-domain point is usable for a hiding proof: `zetaOk`, and `ζ` is
outside the domain of the fixed trace of every inactive circuit that has one
(`verify_after_challenges`, which checks this when inactive fixed traces are
opened). -/
def zetaOkZk {InputProof CommitProof : Type} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (zeta : EF) : Bool :=
  zetaOk proof zeta
    && (List.range sys.circuits.size).all fun ci =>
      proof.active.getD ci false || (sys.preprocessedIndices.getD ci none).isNone
        || !(fieldPowTwo zeta (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight) == 1)

end Constraints

/-! ## The verifiers -/

section Verify

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D]

/-- **The checks that follow the lookup challenges, for a hiding proof**
(`verify_after_challenges` with `is_zk`, `FriBatching::Tensor`): the transcript
of `checkAfterChallengesTensor`, the opening proof checked against
`openingClaimsZk`, and `constraintsOkZk`. -/
def checkAfterChallengesTensorZk (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (sys : System F D)
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) (s : σ)
    (beta gamma acc : EF) : Bool :=
  let ch := mainChallenges chal s proof
  let claims := openingClaimsZk sys proof ch.zeta
  zetaOkZk sys proof ch.zeta
    && tensorCapOk sys.fri (claimShape claims)
    && verifyClaimsFromTensor inputMmcs friMmcs chal ch.state sys.fri claims proof.openingProof
    && constraintsOkZk sys proof beta gamma acc ch.alpha ch.zeta

/-- Multi-arity counterpart of `checkAfterChallengesTensorZk`
(`Fri.verifyClaimsFromTensorMultiArity`). -/
def checkAfterChallengesTensorMultiArityZk (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (sys : System F D)
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) (s : σ)
    (beta gamma acc : EF) : Bool :=
  let ch := mainChallenges chal s proof
  let claims := openingClaimsZk sys proof ch.zeta
  zetaOkZk sys proof ch.zeta
    && tensorCapOk sys.fri (claimShape claims)
    && verifyClaimsFromTensorMultiArity inputMmcs friMmcs chal ch.state sys.fri claims
      proof.openingProof
    && constraintsOkZk sys proof beta gamma acc ch.alpha ch.zeta

/-- **The tensor-batched verifier for one hiding proof**
(`verify_multiple_claims` under a `v6-zk` configuration). As `verifyTensor`,
with `shapeOkZk` and `checkAfterChallengesTensorZk`. -/
def verifyTensorZk (hp : HidingParams) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D) (claims : Array (Array F))
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  shapeOkZk hp sys proof
    && residual proof == 0
    &&
      let lc := lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))
      let acc := claimsAccumulator lc.1 lc.2.1 claims
      acc.1 && checkAfterChallengesTensorZk inputMmcs friMmcs chal sys proof lc.2.2 lc.1
        lc.2.1 acc.2

/-- Multi-arity counterpart of `verifyTensorZk`. -/
def verifyTensorMultiArityZk (hp : HidingParams) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D) (claims : Array (Array F))
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  shapeOkZk hp sys proof
    && residual proof == 0
    &&
      let lc := lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))
      let acc := claimsAccumulator lc.1 lc.2.1 claims
      acc.1 && checkAfterChallengesTensorMultiArityZk inputMmcs friMmcs chal sys proof lc.2.2
        lc.1 lc.2.1 acc.2

/-- The check of shard `shard` of a hiding batch (`verify_batch_shard_from`
with `is_zk`): as `shardOkTensor`, with `shapeOkZk` and
`checkAfterChallengesTensorZk`. -/
def shardOkTensorZk [BEq D] (hp : HidingParams) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (sys : System F D) (s : σ) (beta gamma : EF) (shard : Nat)
    (header : ShardHeader F D)
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  shapeOkZk hp sys proof
    && header.active == proof.active
    && header.stage1Commit == proof.stage1Commit
    && header.logDegrees == proof.logDegrees
    &&
      let acc := claimsAccumulator beta gamma header.claims
      acc.1 && checkAfterChallengesTensorZk inputMmcs friMmcs chal sys proof
        (chal.observe s (observeNat shard)) beta gamma acc.2

/-- Multi-arity counterpart of `shardOkTensorZk`. -/
def shardOkTensorMultiArityZk [BEq D] (hp : HidingParams) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (sys : System F D) (s : σ)
    (beta gamma : EF) (shard : Nat) (header : ShardHeader F D)
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  shapeOkZk hp sys proof
    && header.active == proof.active
    && header.stage1Commit == proof.stage1Commit
    && header.logDegrees == proof.logDegrees
    &&
      let acc := claimsAccumulator beta gamma header.claims
      acc.1 && checkAfterChallengesTensorMultiArityZk inputMmcs friMmcs chal sys proof
        (chal.observe s (observeNat shard)) beta gamma acc.2

/-- **The tensor-batched verifier for a hiding batch** (`System::verify_batch`
under a `v6-zk` configuration). As `verifyBatchTensor`, every shard checked
with `shardOkTensorZk`. The published sum leaving the last circuit of a shard
is not masked, so the residuals are those of `verifyBatchTensor`. -/
def verifyBatchTensorZk [BEq D] (hp : HidingParams) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  let headers := batch.preamble.headers
  headers.size != 0
    && headers.size == batch.proofs.size
    &&
      let lc := lookupChallenges chal
        (chal.observeAll init (batchFirstMessage sys batch.preamble))
      let messages := messagesAccumulator lc.1 lc.2.1
        (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
      messages.1
        && (headers.toList.zip batch.proofs.toList).zipIdx.all (fun (hp', shard) =>
          shardOkTensorZk hp inputMmcs friMmcs chal sys lc.2.2 lc.1 lc.2.1 shard hp'.1 hp'.2)
        && batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0

/-- Multi-arity counterpart of `verifyBatchTensorZk`. -/
def verifyBatchTensorMultiArityZk [BEq D] (hp : HidingParams) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  let headers := batch.preamble.headers
  headers.size != 0
    && headers.size == batch.proofs.size
    &&
      let lc := lookupChallenges chal
        (chal.observeAll init (batchFirstMessage sys batch.preamble))
      let messages := messagesAccumulator lc.1 lc.2.1
        (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
      messages.1
        && (headers.toList.zip batch.proofs.toList).zipIdx.all (fun (hp', shard) =>
          shardOkTensorMultiArityZk hp inputMmcs friMmcs chal sys lc.2.2 lc.1 lc.2.1 shard
            hp'.1 hp'.2)
        && batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0

end Verify

/-! ## The hiding commitment scheme -/

section Hiding

variable {T S D : Type}

/-- A pruned multi-opening of a hiding Merkle tree (`HidingMultiProof`): the
leaf salts, one list per height of the committed matrices, tallest first, each
with one salt per distinct node above a queried index at that height, in
ascending order of node; and the opening proof of the tree whose leaves hold
the rows followed by their salt. -/
structure HidingMultiProof (S P : Type) where
  /-- The salts, by height group, tallest first. -/
  salts : Array (Array S)
  /-- The opening proof of the underlying tree. -/
  pruned : P

/-- The log-heights of the committed matrices, each once, tallest first: the
height groups of `height_groups_tallest_first`. -/
def saltGroups (dims : List Dimensions) : List Nat :=
  (List.range (Merkle.maxLogHeight dims + 1)).reverse.filter (Merkle.hasHeight dims)

/-- The distinct nodes, in ascending order, above the queried indices at
`level` levels above the leaves. -/
def saltNodes (level : Nat) (indices : Array Nat) : List Nat :=
  ((indices.toList.map (· >>> level)).mergeSort fun a b => a ≤ b).eraseRepsBy (· == ·)

/-- The salts of the query at `index`, one per height group, each as a
one-entry row; `none` if a salt is missing. -/
def saltRowsAt (dims : List Dimensions) (salts : Array (Array S)) (indices : Array Nat)
    (index : Nat) : Option (List (Array (T ⊕ S))) :=
  let top := Merkle.maxLogHeight dims
  (saltGroups dims).zipIdx.mapM fun (h, g) => do
    let pos ← (saltNodes (top - h) indices).idxOf? (index >>> (top - h))
    let s ← (salts[g]?).bind (·[pos]?)
    pure #[Sum.inr s]

/-- **The hiding commitment scheme** over a commitment scheme `inner` whose
leaves hold rows of `T ⊕ S` (`verify_hiding_multi_batch`). Every leaf of a
height group hashes the rows of the matrices of that height followed by one
salt. This is `inner` opened on the matrices of `dims` followed by one virtual
matrix of width one per height group, whose row at a query is the salt there:
`Merkle.groupRows` concatenates the rows of one height in batch order, so the
salt comes last, as in `hash_leaf_rows_with_salt`.

The check rejects unless there is one salt list per height group (none when
there is no query), each with one salt per distinct node above the queries, and
one opened row per matrix for each query. -/
def hidingMmcs (inner : Mmcs (T ⊕ S) D) : Mmcs T D where
  MultiProof := HidingMultiProof S inner.MultiProof
  verifyMultiBatch root dims indices openedRows proof :=
    let dimsL := dims.toList
    let top := Merkle.maxLogHeight dimsL
    let groups := saltGroups dimsL
    let saltDims : Array Dimensions := (groups.map fun h => { width := 1, logHeight := h }).toArray
    openedRows.size == indices.size
      && openedRows.all (·.size == dims.size)
      && proof.salts.size == (if indices.isEmpty then 0 else groups.length)
      && groups.zipIdx.all (fun (h, g) =>
        (proof.salts.getD g #[]).size == (saltNodes (top - h) indices).length)
      && match (indices.toList.zip openedRows.toList).mapM (fun (index, rows) =>
          (saltRowsAt dimsL proof.salts indices index).map fun salts =>
            (rows.map (·.map Sum.inl)) ++ salts.toArray) with
        | some extended => inner.verifyMultiBatch root (dims ++ saltDims) indices
            extended.toArray proof.pruned
        | none => false

end Hiding

end Cryptix.CertiFRI.Stark
