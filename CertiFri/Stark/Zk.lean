import CertiFri.Stark.Verifier

/-!
# The multi-stark `v6-zk` verifier

The verifier of multi-stark's zero-knowledge protocol `v6-zk`
(`GoldilocksBlake3V6ZkConfig`, `multi-stark/src/types.rs`), for one proof:
`System::verify_multiple_claims`, `verify_after_challenges` and `verify_shape`
(`multi-stark/src/verifier.rs`) under `is_zk = true`, with the hiding PCS
`HidingSpillableTwoAdicFriPcs::verify` (`src/p3_adapter/spill_zk.rs`) and the
tensor-batched multi-arity FRI verifier `verify_fri_with_batching`
(`src/p3_adapter/fri_batching.rs`). The specification, with each step cited
to the Rust code, is `docs/v6-zk-verifier.md`.

It is the tensor-batched multi-arity verifier `verifyTensorMultiArity`
(`CertiFri/Stark/Verifier.lean`) with these changes, and with the commitment
schemes and the challenger instantiated for `v6-zk` by the caller
(`CertiFriP3/V6Zk.lean`: salted Merkle leaves, `v6-zk` domain separation, the
`v6-zk` challenger seed):

* **Shape** (`shapeOkZk`): every active trace has at least
  `ZkParams.minLogDegree` rows (log), the quotient of a circuit has
  `2 * quotientDegreeZk` chunks, where `quotientDegreeZk` is
  `max(d, 1).nextPowerOfTwo` (`quotient_degree_for(true)`), and the proof
  carries one more quotient-round matrix, the `W_R`-column randomizer `R(X)`,
  and, with more than one active circuit, one more lookup-round matrix, the
  `(n - 1) * D`-column accumulator mask `U(X)`.
* **Openings** (`openingClaimsZk`): the claims of `openingClaims`, with the mask
  opened at `ζ` on the smallest trace domain and the randomizer at `ζ` on the
  largest, and then every domain doubled (`logDegree + 1`): every committed
  polynomial has degree below twice its domain (2x odd-coset blinding).
* **Constraints** (`circuitOkZk`): the quotient is reassembled from its
  `2 * quotientDegreeZk` blinded chunks; with more than one active circuit
  the lookup boundary term is injected on the first row instead of the last,
  normalised by `1 / n` instead of `1 / (n * g)`, and corrected by the
  telescoping masks `- U_p(ζ) + U_(p-1)(ζ)`.
* **Out-of-domain point** (`zetaOkZk`): also outside the domain of every
  inactive fixed trace, as multi-stark checks.
* **Grinding witnesses** (`powAdmissible`): at zero bits a witness must be
  zero (`pow_witnesses_admissible`).

The randomizer and the masks enter no constraint except through the opening
proof (and, for the masks, the lookup boundary term): they hide the batched
FRI codeword and the accumulators; soundness does not depend on their values.

Nothing is proved here. The plan of the soundness proof is in
`docs/v6-zk-verifier.md`; the lemmas proved so far are in
`Proofs/CertiFriProofs/Exec/Zk/`.
-/

namespace CertiFri.Stark

open CertiFri.Fri

/-! ## Parameters -/

/-- The values of a `v6-zk` configuration the verifier checks a proof
against, besides the FRI parameters. -/
structure ZkParams where
  /-- Columns of the randomizer polynomial `R(X)` (`W_R`; at least 4). -/
  randomizerWidth : Nat
  /-- Least log trace height of an active circuit (the HVZK floor). -/
  minLogDegree : Nat
  /-- Largest log trace height: `twoAdicity - 1 - logBlowup`. -/
  maxLogDegree : Nat
  /-- Largest log size of a quotient domain (`max_log_quotient_domain`). -/
  maxLogQuotientDomain : Nat
  /-- Largest number of quotient chunks per circuit before blinding
  (`max_quotient_degree`: the blowup). -/
  maxQuotientDegree : Nat
  /-- Grinding bits must stay below this (`min(usize::BITS, Witness::bits())`). -/
  maxPowBits : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `ZK_RANDOMIZER_WIDTH`: the least admissible randomizer width. -/
def zkRandomizerWidthMin : Nat := 4

/-- The arity-aware HVZK floor of `min_zk_log_degree(num_queries, ext_degree,
max_log_arity)` (multi-stark at CertiFRI 2c2f50a and later; ix 6cb0725a2):
`log2(next_pow2((q << max(mla, 1)) + 2 D))`. -/
def minZkLogDegree (numQueries extDegree maxLogArity : Nat) : Nat :=
  Nat.log2 ((numQueries <<< max maxLogArity 1) + 2 * extDegree).nextPowerOfTwo

/-- The pre-2c2f50a floor `log2(next_pow2(2 q + 2 D))` (multi-stark at
CertiFRI e815d47, which ix pins). Its value is what an e815d47 prover's
challenger seed binds. -/
def minZkLogDegreeLegacy (numQueries extDegree : Nat) : Nat :=
  Nat.log2 (2 * numQueries + 2 * extDegree).nextPowerOfTwo

/-- The configuration values of `GoldilocksV6ZkConfig::with_options` for FRI
parameters `fri`, a field of two-adicity `twoAdicity`, an extension of degree
`extDegree` and randomizer width `randomizerWidth`, with the arity-aware floor. -/
def ZkParams.ofFri (fri : FriParams) (twoAdicity extDegree : Nat)
    (randomizerWidth : Nat := zkRandomizerWidthMin) : ZkParams where
  randomizerWidth
  minLogDegree := minZkLogDegree fri.numQueries extDegree fri.maxLogArity
  maxLogDegree := twoAdicity - 1 - fri.logBlowup
  maxLogQuotientDomain := twoAdicity
  maxQuotientDegree := 2 ^ fri.logBlowup
  maxPowBits := 64

/-! ## Shape -/

section Shape

variable {F EF D InputProof CommitProof : Type}

/-- The number of quotient chunks of a circuit before blinding under `v6-zk`
(`Circuit::quotient_degree_for(true)`): `max(d, 1).nextPowerOfTwo`. The proof
opens twice as many blinded chunks. -/
def Circuit.quotientDegreeZk (c : Circuit F) : Nat :=
  (max c.maxConstraintDegree 1).nextPowerOfTwo

/-- Whether the accumulators are masked: more than one active circuit
(`use_zk_acc_mask`). -/
def masked (proof : Proof F EF D InputProof CommitProof) : Bool :=
  decide (1 < (activeIndices proof.active).length)

/-- **The proof has the shape the `v6-zk` system fixes** (`verify_shape` with
`is_zk = true`): `shapeOk`'s conditions, with the `v6-zk` quotient width, the
height floor and bounds, the randomizer matrix and the mask matrix. -/
def shapeOkZk [FieldOps F] [FieldOps EF] [ExtensionOps F EF] (zp : ZkParams)
    (sys : System F D) (proof : Proof F EF D InputProof CommitProof) : Bool :=
  let d := ExtensionOps.degree (F := F) (EF := EF)
  let act := activeIndices proof.active
  let n := act.length
  let numPreprocessed := (sys.preprocessedIndices.toList.filter Option.isSome).length
  sys.circuits.size != 0
    && decide (zkRandomizerWidthMin ≤ zp.randomizerWidth) && decide (1 ≤ sys.fri.logBlowup)
    && proof.active.size == sys.circuits.size
    && n != 0
    && proof.logDegrees.size == n
    && sys.preprocessedCommit.isNone == (numPreprocessed == 0)
    && proof.preprocessedOpened.size == numPreprocessed
    && (List.range sys.circuits.size).all (fun ci =>
      proof.active.getD ci false || (sys.preprocessedIndices.getD ci none).isNone
        || rowsOk (preprocessedRows sys proof ci) 1 (sys.circuits.getD ci default).preprocessedWidth)
    && proof.stage1Opened.size == n
    && proof.stage2Opened.size == n + (if masked proof then 1 else 0)
    && (!masked proof || rowsOk (proof.stage2Opened.getD n #[]) 1 ((n - 1) * d))
    && proof.quotientOpened.size == n + 1
    && rowsOk (proof.quotientOpened.getD n #[]) 1 zp.randomizerWidth
    && proof.intermediateAccumulators.size == n
    && act.zipIdx.all (fun (ci, pos) =>
      let c := sys.circuits.getD ci default
      let k := proof.logDegrees.getD pos 0
      let q := c.quotientDegreeZk
      (c.preprocessedHeight == 0 || 2 ^ k == c.preprocessedHeight)
        && decide (q ≤ zp.maxQuotientDegree)
        && decide (zp.minLogDegree ≤ k)
        && decide (k ≤ zp.maxLogDegree) && decide (k < 64)
        && decide (k + 1 + Nat.log2 q ≤ zp.maxLogQuotientDomain)
        && rowsOk (proof.stage1Opened.getD pos #[]) 2 c.mainWidth
        && rowsOk (proof.stage2Opened.getD pos #[]) 2 c.stage2Width
        && ((sys.preprocessedIndices.getD ci none).isNone
          || rowsOk (preprocessedRows sys proof ci) 2 c.preprocessedWidth)
        && rowsOk (proof.quotientOpened.getD pos #[]) 1 (2 * q * d))

/-- The grinding witnesses are admissible (`pow_witnesses_admissible`): the
bit counts are below `maxPowBits`, and at zero bits the witness is zero (the
challenger neither absorbs nor checks it, so it must not be free). -/
def powAdmissible [FieldOps F] (zp : ZkParams) (params : FriParams)
    (proof : FriProof F EF D InputProof CommitProof) : Bool :=
  decide (params.commitPowBits < zp.maxPowBits) && decide (params.queryPowBits < zp.maxPowBits)
    && (params.commitPowBits != 0 || proof.commitPowWitnesses.all (· == 0))
    && (params.queryPowBits != 0 || proof.queryPowWitness == 0)

end Shape

/-! ## Openings -/

section Openings

variable {F EF D InputProof CommitProof : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
  [ExtensionOps F EF]

/-- The least and the largest log trace height of the active circuits. -/
def minLogDegree (proof : Proof F EF D InputProof CommitProof) : Nat :=
  proof.logDegrees.foldl min (proof.logDegrees.getD 0 0)

/-- The largest log trace height of the active circuits. -/
def maxLogDegreeOf (proof : Proof F EF D InputProof CommitProof) : Nat :=
  proof.logDegrees.foldl max 0

/-- A claim with every matrix domain doubled: under 2x odd-coset blinding a
committed polynomial on a domain of `2 ^ k` points has degree below `2 ^ (k + 1)`
(`HidingSpillableTwoAdicFriPcs::verify`). -/
def doubleDomains (claims : Array (CommitmentOpening EF D)) : Array (CommitmentOpening EF D) :=
  claims.map fun c => { c with matrices := c.matrices.map fun m => { m with logDegree := m.logDegree + 1 } }

/-- **The claims the `v6-zk` opening proof is checked against.** Those of
`openingClaims`, with the accumulator mask `U` (masked proofs only) appended to
the lookup round, opened at `ζ` on the smallest trace domain, and the randomizer
`R` appended to the quotient round, opened at `ζ` on the largest; then every
domain doubled. -/
def openingClaimsZk (sys : System F D) (proof : Proof F EF D InputProof CommitProof) (zeta : EF) :
    Array (CommitmentOpening EF D) :=
  let n := (activeIndices proof.active).length
  let base := openingClaims sys proof zeta
  let maskMat := matrixOpening (minLogDegree proof) [zeta] (proof.stage2Opened.getD n #[])
  let randMat := matrixOpening (maxLogDegreeOf proof) [zeta] (proof.quotientOpened.getD n #[])
  let withMask :=
    if masked proof then base.modify 1 (fun c => { c with matrices := c.matrices.push maskMat })
    else base
  doubleDomains (withMask.modify 2 fun c => { c with matrices := c.matrices.push randMat })

end Openings

/-! ## Constraints -/

section Constraints

variable {F EF : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]

/-- **The `v6-zk` constraint check of one circuit** with a trace of `2 ^ k` rows.

As `circuitOk`, except that the quotient is reassembled from
`2 * quotientDegreeZk` chunks, and that with masked accumulators (`masked`) the
lookup boundary term `Δ = nextAcc - acc + maskDelta` is normalised by `1 / n`
and injected with the first-row selector; unmasked, by `1 / (n * g)` with the
last-row selector (`maskDelta` is then zero). -/
def circuitOkZk (c : Circuit F) (k : Nat) (beta gamma acc nextAcc alpha zeta : EF)
    (preprocessed main stage2 : Array (Array EF)) (quotientRow : Array EF)
    (masked : Bool) (maskDelta : Array EF) : Bool :=
  let d := ExtensionOps.degree (F := F) (EF := EF)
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
  let n : F := fieldOfNat (2 ^ k)
  let norm : F := if masked then n⁻¹ else (n * TwoAdicOps.twoAdicGenerator (F := F) k)⁻¹
  let deltaScaled : Array EF := Array.ofFn (n := d) fun j =>
    (publics.getD (3 * d + j.val) 0 - publics.getD (2 * d + j.val) 0 + maskDelta.getD j.val 0)
      * ExtensionOps.embed norm
  let selector := if masked then sels.isFirstRow else sels.isLastRow
  let values := c.graph.constraintValues buf
    ++ logupConstraintValues F c.graph.lookups buf view.stage2 view.stage2Next publics deltaScaled
      selector c.lookupGroupSize
  let composition := values.foldl (fun folded v => folded * alpha + v) 0
  composition * sels.invVanishing
    == quotientValue (F := F) (2 * c.quotientDegreeZk) (fieldPowTwo zeta k) quotientRow

/-- The mask correction of the lookup boundary term of the circuit at active
position `pos` of `n`: `- U_pos(ζ) + U_(pos-1)(ζ)`, coordinate by coordinate,
each term present only where that mask exists. -/
def maskDelta (d n pos : Nat) (maskRow : Array EF) : Array EF :=
  Array.ofFn (n := d) fun j =>
    (if pos + 1 < n then -maskRow.getD (pos * d + j.val) 0 else 0)
      + (if 0 < pos then maskRow.getD ((pos - 1) * d + j.val) 0 else 0)

variable {D : Type} [Inhabited D]

/-- The out-of-domain point is usable: `zetaOk`, and `ζ` is outside the
domain of every inactive fixed trace. -/
def zetaOkZk {InputProof CommitProof : Type} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (zeta : EF) : Bool :=
  zetaOk proof zeta
    && (List.range sys.circuits.size).all fun ci =>
      proof.active.getD ci false || (sys.preprocessedIndices.getD ci none).isNone
        || !(fieldPowTwo zeta (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight) == 1)

/-- The `v6-zk` constraint checks of all active circuits. -/
def constraintsOkZk {InputProof CommitProof : Type} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (beta gamma acc alpha zeta : EF) : Bool :=
  let d := ExtensionOps.degree (F := F) (EF := EF)
  let act := activeIndices proof.active
  let n := act.length
  let maskRow := (proof.stage2Opened.getD n #[]).getD 0 #[]
  act.zipIdx.all fun (ci, pos) =>
    circuitOkZk (sys.circuits.getD ci default) (proof.logDegrees.getD pos 0) beta gamma
      (if pos = 0 then acc else proof.intermediateAccumulators.getD (pos - 1) 0)
      (proof.intermediateAccumulators.getD pos 0) alpha zeta
      (preprocessedRows sys proof ci) (proof.stage1Opened.getD pos #[])
      (proof.stage2Opened.getD pos #[]) ((proof.quotientOpened.getD pos #[]).getD 0 #[])
      (masked proof) (maskDelta d n pos maskRow)

end Constraints

/-! ## The verifier -/

section Verify

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D]

/-- **The `v6-zk` checks that follow the lookup challenges**
(`verify_after_challenges`, `is_zk = true`): from the challenger in state `s`,
the out-of-domain point is usable, the tensor-batch shape is within the proved
cap, the opening proof verifies the doubled-domain claims (including the mask
and the randomizer), and every active circuit passes its `v6-zk` constraint
check. -/
def checkAfterChallengesZk (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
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

/-- **The multi-stark `v6-zk` verifier, for one proof.** Accept `proof` as a
proof for the system `sys` with the public claims `claims`.

`inputMmcs` and `friMmcs` are the hiding commitment schemes, `chal` the
`v6-zk` challenger and `init` its state after the `v6-zk` seed and the
`v6` shape prefix (extension degree, modulus tag, verifying-key digest); see
`CertiFri.P3.verifyV6Zk`. -/
def verifyZk (zp : ZkParams) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D) (claims : Array (Array F))
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  shapeOkZk zp sys proof
    && residual proof == 0
    && powAdmissible zp sys.fri proof.openingProof
    &&
      let lc := lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))
      let acc := claimsAccumulator lc.1 lc.2.1 claims
      acc.1 && checkAfterChallengesZk inputMmcs friMmcs chal sys proof lc.2.2 lc.1 lc.2.1 acc.2

end Verify

end CertiFri.Stark
