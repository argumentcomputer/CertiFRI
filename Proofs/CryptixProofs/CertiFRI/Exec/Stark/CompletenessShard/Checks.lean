import CryptixProofs.CertiFRI.Exec.Stark.HonestProver

/-!
# Completeness of one shard: the checks and the hypotheses

The runnable checks on the key and the witness of a shard (`rankOk`, `shardWitnessOk`,
`pcsShapeOk`), the honest polynomials of a shard (`ShardPolys.Honest`), the good opening points
(`ShardPointsGood`) and the opening check of the pinned verifier (`pinnedPcsCheck`), the
hypotheses of `shardOkPinned_honest` (`Exec/Stark/CompletenessShard.lean`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

/-! ## Runnable checks on the key and the witness -/

section Checks

variable (sys : System F D)

/-- The position of every fixed trace under the commitment is its rank among the circuits with a
fixed trace. -/
def rankOk : Bool :=
  (List.range sys.preprocessedIndices.size).all fun ci =>
    match sys.preprocessedIndices.getD ci none with
    | some v => v == fixedRank sys ci
    | none => true

/-- **The shape check of the witness of a shard**: one bit per circuit, some circuit active, one
log trace height per active circuit, each within the supported size with its quotient domain, and
equal to the height of the circuit's fixed trace if it has one. -/
def shardWitnessOk (w : ShardWitness F) : Bool :=
  w.active.size == sys.circuits.size
    && !(activeIndices w.active).isEmpty
    && w.logDegrees.size == (activeIndices w.active).length
    && (activeIndices w.active).zipIdx.all fun (ci, pos) =>
      let c := sys.circuits.getD ci default
      let k := w.logDegrees.getD pos 0
      decide (k ≤ sys.maxLogDegree) && decide (k + Nat.log2 c.quotientDegree ≤ sys.maxLogDegree)
        && (c.preprocessedHeight == 0 || 2 ^ k == c.preprocessedHeight)

/-- **The opening proof accepts the shape of the claims of a shard**: there is a query, folding is
allowed, every committed matrix is at least as tall as the final height, the first domain exists
in the field, and the shape is within the cap of the tensor batching (`tensorCapOk`). -/
def pcsShapeOk (d : ℕ) (w : ShardWitness F) : Bool :=
  let shape := starkShapePinned sys d w.active w.logDegrees
  sys.fri.numQueries != 0 && sys.fri.maxLogArity != 0
    && shape.flatten.all (fun m => decide (sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup))
    && decide (logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    && tensorCapOk sys.fri shape

end Checks

/-! ## Honest polynomials and good points -/

section Honest

variable [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- The columns of the circuit `ci` at active position `pos`, for the challenges `β`, `γ`, `α` and
the lookup sum `acc` entering the shard. -/
noncomputable def ShardPolys.colsAt (P : ShardPolys K) (β γ acc α : K) (ci pos : ℕ) : Columns K :=
  ⟨fixedCol M sys T ci, P.main pos, P.stage2 β γ acc pos, P.quotient β γ acc α pos⟩

/-- **The polynomials of a shard are honest** for the lookup challenges `β`, `γ` and the lookup
sum `acc` entering the shard: for every active circuit, with `k` its log trace height,

* every column has degree below `2 ^ k`;
* every column takes base-field values at base-field points;
* for every constraint challenge `α`, the folded constraints (`compPoly`) are `X ^ 2 ^ k - 1`
  times the quotient reassembled from its coordinate columns (`quotientPoly`). -/
structure ShardPolys.Honest (w : ShardWitness F) (P : ShardPolys K) (β γ acc : K) : Prop where
  /-- Degrees. -/
  deg : ∀ α, ∀ p ∈ (activeIndices w.active).zipIdx, ∀ col,
    (P.main p.2 col).natDegree < 2 ^ w.logDegrees.getD p.2 0 ∧
      (P.stage2 β γ acc p.2 col).natDegree < 2 ^ w.logDegrees.getD p.2 0 ∧
      (P.quotient β γ acc α p.2 col).natDegree < 2 ^ w.logDegrees.getD p.2 0
  /-- Base-field values at base-field points. -/
  mem : ∀ α, ∀ p ∈ (activeIndices w.active).zipIdx, ∀ col, ∀ x ∈ baseField M,
    (P.main p.2 col).eval x ∈ baseField M ∧ (P.stage2 β γ acc p.2 col).eval x ∈ baseField M ∧
      (P.quotient β γ acc α p.2 col).eval x ∈ baseField M
  /-- The quotient identity. -/
  identity : ∀ α, ∀ p ∈ (activeIndices w.active).zipIdx,
    compPoly M.base.toModel M.extData.d M.extData.table (sys.circuits.getD p.1 default)
        (2 ^ w.logDegrees.getD p.2 0) (M.gen (w.logDegrees.getD p.2 0))
        (P.colsAt M sys T β γ acc α p.1 p.2)
        (M.extData.publics β γ (P.accIn β γ acc p.2) (P.accOut β γ acc p.2))
        (deltaScaled M.extData.d (2 ^ w.logDegrees.getD p.2 0) (M.gen (w.logDegrees.getD p.2 0))
          (M.extData.publics β γ (P.accIn β γ acc p.2) (P.accOut β γ acc p.2))) α =
      (X ^ 2 ^ w.logDegrees.getD p.2 0 - 1) *
        Model.quotientPoly M.extData.basis M.extData.d (2 ^ w.logDegrees.getD p.2 0)
          (sys.circuits.getD p.1 default).quotientDegree (P.colsAt M sys T β γ acc α p.1 p.2)

/-- **The opening points of a shard are good**: `ζ` and `z₀` are not zero and lie outside the
trace domain of every active circuit, and `ζ`, its successor on the trace domain of the matrix and
`z₀` lie outside the coset of every committed matrix of the shard. -/
def ShardPointsGood (w : ShardWitness F) (ζ z0 : K) : Prop :=
  ζ ≠ 0 ∧ z0 ≠ 0 ∧
    (∀ pos < (activeIndices w.active).length,
      ζ ^ 2 ^ w.logDegrees.getD pos 0 ≠ 1 ∧ z0 ^ 2 ^ w.logDegrees.getD pos 0 ≠ 1) ∧
    ∀ m ∈ (starkShapePinned sys M.extData.d w.active w.logDegrees).flatten,
      ζ ∉ M.coset (m.logDegree + sys.fri.logBlowup) ∧
        ζ * M.gen m.logDegree ∉ M.coset (m.logDegree + sys.fri.logBlowup) ∧
        z0 ∉ M.coset (m.logDegree + sys.fri.logBlowup)

end Honest

/-! ## The opening check -/

section Pcs

/-- The opening check of the pinned verifier: tensor batching, with variable-arity folding if
`multiArity`. -/
def pinnedPcsCheck [Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (s : σ) (params : FriParams)
    (claims : Array (CommitmentOpening EF D))
    (op : FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  if multiArity then verifyClaimsFromTensorMultiArity inputMmcs friMmcs chal s params claims op
  else verifyClaimsFromTensor inputMmcs friMmcs chal s params claims op

end Pcs

end Cryptix.CertiFRI.Exec.Stark
