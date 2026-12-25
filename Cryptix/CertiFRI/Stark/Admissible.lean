import Cryptix.CertiFRI.Params
import Cryptix.CertiFRI.Stark.Logup
import Cryptix.CertiFRI.Stark.System
import Cryptix.CertiFRI.Stark.Verifier

/-!
# Checks on a verifying key and on the sizes of a batch

The soundness theorems of the STARK (`Proofs/`) take, besides the parameters
of the opening proof, three kinds of hypotheses that are about data and not
about the adversary:

* properties of the system: no circuit without a fixed trace has fixed
  columns (`System.FixedOk`), no fixed trace is taller than the largest
  supported trace (`System.HeightOk`), and the lookups of every circuit read
  only the fixed trace, the main trace and the row selectors
  (`Circuit.LookupsPlain`);
* numeric inequalities between the size of the system, the size bounds of a
  batch and the order of the field, which make every round error at most
  `(3 / 4) / 2 ^ 128`;
* that an accepted batch is within the size bounds (`BatchCoveredPruned`) and,
  under stage-1 pinning, within the row budgets (`BatchCoveredPinned`).

This file computes each of them as a `Bool`. What a `true` result means is
stated here in terms of these definitions (`*_spec`), and in terms of the
propositions the theorems use in `Proofs/CryptixProofs/CertiFRI/Exec/Stark/AdmissibleSound.lean`.

## Contents

* `BatchBounds`: the size bounds of a batch. `Profile`: the parameters of the
  opening proof, the size bounds, the Johnson list size `L`, whether proofs
  are hiding, and whether inactive fixed traces are rejected. The byte-level
  verifier of a profile is `Profile.verifyBytes` (`Cryptix/CertiFRI/P3/VerifyBytes.lean`),
  or `Profile.verifyBytesPinned` under stage-1 pinning. `Profile.oneShard`: the
  profile of proofs of one shard.
* `Admissible.constraintBound`, `zetaBound`, `cosetBound`, `itemBound`,
  `lenBound`, `maxWidthBound`, `maxOpeningsBound`: the degree and size bounds
  the round errors of the STARK are made of. They are equal by definition to
  the ones of the proofs.
* `Admissible.numericOk`: every round error, the lookup rounds multiplied by
  `L`, is at most `(3 / 4) / 2 ^ 128` over an extension with `p ^ d`
  elements, and every number the bounds allow is below `p`.
* `Admissible.openingOk`: the widths, the number of opening points and the
  trace heights are within the tensor batching of the opening proof
  (`2 ^ 32` each), as the unique-decoding opening bound needs.
* `Admissible.headerRows`, `preambleRows`, `rowItemBound`: the rows of a
  batch, read off its headers, weighted per circuit; the number of lookup
  messages of a batch within the row budget.
* `Admissible.rowBudgetOk`: a batch is within the row budgets of the bounds,
  checked on its headers by the pinned byte-level verifier.
* `Admissible.pinningOk`, `Admissible.mainWidthOk`: every round error of the
  pinned verifier is within `(3 / 4) / 2 ^ 128`, with the pinning round and
  the lookup rounds bounded through the row budgets, and every circuit has a
  main column, as the soundness theorems of the pinned verifier need.
* `Admissible.singleOk`: one circuit and bounds of one shard, as the
  Johnson-regime lookup-balance theorems without pinning need.
* `Admissible.batchCoveredOk`: a batch is within the size bounds.
* `Admissible.fixedActiveOk`: every shard of a batch activates every circuit
  with a fixed trace.
* `Admissible.fixedOk`, `heightOk`, `lookupsPlainOk`, and their conjunction
  `System.admissible`: the checks on the verifying key alone.
-/

namespace Cryptix.CertiFRI.Stark

/-- Bounds on the sizes of what a prover sends: the number of shards, the
number of public claims of a shard, the number of messages of a batch, the
length of a claim or of a message, and two row budgets of a batch.

The row budgets bound sums over the pairs (shard, active circuit) of a batch,
read off the shard headers (`Admissible.preambleRows`): `rows` bounds the sum
of the trace heights `2 ^ k`, `lookupRows` the sum of the trace heights times
the number of lookups of the circuit. Only the verifier with stage-1 pinning
reads them (`Admissible.rowBudgetOk`). -/
structure BatchBounds where
  /-- The number of shards. -/
  shards : Nat
  /-- The number of public claims of a shard. -/
  claims : Nat
  /-- The number of messages of a batch. -/
  messages : Nat
  /-- The length of a claim or of a message. -/
  len : Nat
  /-- The sum of the trace heights of the active circuits of all shards. -/
  rows : Nat
  /-- The sum of the trace heights of the active circuits of all shards, each
  times the number of lookups of its circuit. -/
  lookupRows : Nat
  deriving Repr, DecidableEq, Inhabited

/-- **A verification profile**: what a deployment of the verifier fixes
besides the verifying key.

* `fri`: the parameters of the opening proof. A key is accepted only if it has
  exactly these. Its `maxLogArity` is the folding arity: `1` (or `0`) folds by
  two, more selects the multi-arity verifier.
* `bounds`: the size bounds of a batch; a larger batch is rejected before it
  is verified. Under stage-1 pinning this includes the row budgets
  `bounds.rows` and `bounds.lookupRows`, checked on the shard headers.
* `listSize`: the list size `L` of the Johnson balls the round errors of the
  soundness statement are taken over; `1` up to the unique-decoding radius.
  The verifier does not read it.
* `zk`: whether proofs are made with the hiding (zero-knowledge) commitment
  scheme.
* `rejectInactivePreprocessed`: whether a batch is rejected when one of its
  shards leaves a circuit with a fixed trace inactive. multi-stark accepts
  such batches; the soundness theorems do not need the restriction.
* `stage1Pinning`: whether batches pin their stage-1 columns at an
  out-of-domain point before the lookup challenges
  (`Cryptix/CertiFRI/Stark/Pinned.lean`). The key must carry the same flag. Meant for
  multi-circuit, multi-shard profiles.
* `statementChecks`: whether the statement a batch is checked against is
  rejected unless every claim and every message is on a channel of the key
  with its arity and every message has multiplicity `1` or `-1`
  (`Model.statementOk`, `Cryptix/CertiFRI/Stark/Statement.lean`). Lookup balance
  over the integers, message by message, is stated for such statements. -/
structure Profile where
  /-- The parameters of the opening proof. -/
  fri : FriParams
  /-- The size bounds of a batch. -/
  bounds : BatchBounds
  /-- The list size of the Johnson balls. -/
  listSize : Nat
  /-- Whether proofs are hiding. -/
  zk : Bool
  /-- Whether every circuit with a fixed trace must be active in every shard. -/
  rejectInactivePreprocessed : Bool := false
  /-- Whether batches pin their stage-1 columns before the lookup challenges. -/
  stage1Pinning : Bool := false
  /-- Whether the statement must pass `Model.statementOk`. -/
  statementChecks : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- **The profile of proofs of one shard** under `P`: batches of at most one
shard and no messages, otherwise as `P` (row budgets included). Under stage-1
pinning a single proof is a pinned batch of one shard (multi-stark's
`prove_one_shard`), checked by `Profile.verifyBytesPinned` of this profile. -/
def Profile.oneShard (P : Profile) : Profile :=
  { P with bounds := { P.bounds with shards := 1, messages := 0 } }

namespace Admissible

variable {F D : Type}

/-! ## The degree and size bounds -/

/-- A bound on the degree of a node, given those of the earlier nodes in
`buf`, for columns of degree `dcol` and first-row and last-row selectors of
degree `dsel`. -/
def nodeDeg (dcol dsel : Nat) (buf : Array Nat) : Node F → Nat
  | .const _ => 0
  | .var _ => dcol
  | .pub _ => 0
  | .isFirstRow => dsel
  | .isLastRow => dsel
  | .isTransition => 1
  | .add a b => max (buf.getD a 0) (buf.getD b 0)
  | .sub a b => max (buf.getD a 0) (buf.getD b 0)
  | .mul a b => buf.getD a 0 + buf.getD b 0
  | .neg a => buf.getD a 0

/-- The degree bounds of all nodes, first to last. -/
def sweepDeg (dcol dsel : Nat) (nodes : Array (Node F)) : Array Nat :=
  nodes.foldl (fun buf node => buf.push (nodeDeg dcol dsel buf node)) #[]

/-- The largest degree bound of a node of the graph. -/
def maxNodeDeg (dcol dsel : Nat) (nodes : Array (Node F)) : Nat :=
  (sweepDeg dcol dsel nodes).foldl max 0

/-- A bound on the degree of the polynomial the out-of-domain check of a
circuit is about, for a trace domain of order `n` and columns of degree at most
`dcol`: the folded constraints, each at most `lookupGroupSize + 1` factors of
node degree, or the vanishing polynomial times the reassembled quotient. -/
def zetaDegree (c : Circuit F) (n dcol : Nat) : Nat :=
  max ((max c.lookupGroupSize 1 + 1)
      * max (maxNodeDeg dcol (n - 1) c.graph.nodes) (max dcol (n - 1)))
    (n * c.quotientDegree + dcol)

/-- The largest number of constraint values of a circuit of the system, for an
extension of degree `d`: its zeros, and `d` coordinates per group of
lookups. -/
def constraintBound (sys : System F D) (d : Nat) : Nat :=
  (sys.circuits.toList.map fun c =>
    c.graph.zeros.size + lookupGroups c.graph.lookups.size c.lookupGroupSize * d).foldr max 0

/-- The largest degree of the polynomial the out-of-domain check is about,
over the circuits of the system and the supported trace heights. -/
def zetaBound (sys : System F D) : Nat :=
  (sys.circuits.toList.map fun c =>
    ((List.range (sys.maxLogDegree + 1)).map fun k => zetaDegree c (2 ^ k) (2 ^ k)).foldr max
      0).foldr max 0

/-- A bound on the number of out-of-domain points that fall on a coset of the
proof: at most four matrices per circuit, two excluded points per point of a
coset, and no coset larger than the largest supported one. -/
def cosetBound (sys : System F D) : Nat :=
  8 * sys.circuits.size * 2 ^ (sys.maxLogDegree + sys.fri.logBlowup)

/-- A bound on the number of lookup messages of a batch within the size
bounds: the claims and one message per row and lookup of every circuit, for
every shard, and the messages of the batch. -/
def itemBound (sys : System F D) (B : BatchBounds) : Nat :=
  B.shards * (B.claims +
    (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size).sum)
    + B.messages

/-- A bound on the length of a lookup message. -/
def lenBound (sys : System F D) (B : BatchBounds) : Nat :=
  max B.len ((sys.circuits.toList.map fun c =>
    (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0).foldr max 0)

/-- The rows of the active circuits of a shard header, each trace height
`2 ^ k` (read off the header) times the weight `w` of its circuit. -/
def headerRows (w : Circuit F → Nat) (sys : System F D) (h : ShardHeader F D) : Nat :=
  ((activeIndices h.active).zipIdx.map fun p =>
    2 ^ h.logDegrees.getD p.2 0 * w (sys.circuits.getD p.1 default)).sum

/-- The weighted rows of all shards of a preamble (`headerRows`). With the
weight `1` this is the sum of the trace heights of the pairs (shard, active
circuit); with the number of lookups of the circuit, the number of lookup
messages the traces send. -/
def preambleRows (w : Circuit F → Nat) (sys : System F D) (pre : BatchPreamble F D) : Nat :=
  (pre.headers.toList.map (headerRows w sys)).sum

/-- Every log trace height of every header is at most `maxLogDegree`. The
verifier rejects any other header later (`shapeOk`); checked first here, it
keeps the sums of `rowBudgetOk` within `2 ^ maxLogDegree` per term. -/
def logDegreesOk (sys : System F D) (pre : BatchPreamble F D) : Bool :=
  pre.headers.all fun h => h.logDegrees.all fun k => decide (k ≤ sys.maxLogDegree)

/-- **The row budgets of a batch**, checked on its headers alone: every log
trace height is supported, the trace heights of the pairs (shard, active
circuit) sum to at most `B.rows`, and the trace heights times the number of
lookups of the circuit sum to at most `B.lookupRows`. -/
def rowBudgetOk (sys : System F D) (B : BatchBounds) (pre : BatchPreamble F D) : Bool :=
  logDegreesOk sys pre &&
    decide (preambleRows (fun _ => 1) sys pre ≤ B.rows) &&
    decide (preambleRows (fun c => c.graph.lookups.size) sys pre ≤ B.lookupRows)

/-- A bound on the number of lookup messages of a batch within the size bounds
and the row budget `lookupRows`: the claims of every shard, the messages the
traces send, and the messages of the batch. -/
def rowItemBound (B : BatchBounds) : Nat :=
  B.shards * B.claims + B.lookupRows + B.messages

/-- The largest number that the soundness theorems need to be distinguished
from the others in the field: the number of circuits, the largest log trace
height, and the size bounds. -/
def boundsMax (sys : System F D) (B : BatchBounds) : Nat :=
  max (max (max sys.circuits.size sys.maxLogDegree) (max B.shards B.claims))
    (max B.messages B.len)

/-- The width of the widest matrix a circuit of the system commits, for an
extension of degree `d`: its main trace, its lookup trace, its quotient
(`quotientDegree` chunks of `d` columns each), or its fixed trace. -/
def maxWidthBound (sys : System F D) (d : Nat) : Nat :=
  (sys.circuits.toList.map fun c =>
    max (max c.mainWidth c.stage2Width) (max (c.quotientDegree * d) c.preprocessedWidth)).foldr
    max 0

/-- A bound on the number of opening points at one height in a shard: two for
the main trace, two for the lookup trace, one for the quotient and two for the
fixed trace of each circuit. -/
def maxOpeningsBound (sys : System F D) : Nat :=
  7 * sys.circuits.size

/-! ## The numeric check -/

/-- `x / p ^ d ≤ (3 / 4) / 2 ^ 128`, cleared of denominators: a round whose
error is `x` points out of `p ^ d` is within the per-query budget. -/
def securityOk (p d x : Nat) : Bool :=
  decide (4 * 2 ^ 128 * x ≤ 3 * p ^ d)

/-- **The numeric check** of a system and size bounds, over an extension with
`p ^ d` elements and Johnson balls of at most `L` tuples:

* the constraint round: `L · (constraintBound − 1)` points;
* the out-of-domain round: `L · zetaBound + cosetBound` points;
* the two lookup rounds: `L · 2 · itemBound` and
  `L · 2 · itemBound · lenBound` points;

each within `(3 / 4) / 2 ^ 128`; and every number the bounds allow is below
`p`, so that the transcript encodes it injectively. -/
def numericOk (p d L : Nat) (B : BatchBounds) (sys : System F D) : Bool :=
  securityOk p d (L * (constraintBound sys d - 1)) &&
    securityOk p d (L * zetaBound sys + cosetBound sys) &&
    securityOk p d (L * (2 * itemBound sys B)) &&
    securityOk p d (L * (2 * itemBound sys B * lenBound sys B)) &&
    decide (boundsMax sys B < p)

/-- The numeric check of a profile, over an extension with `p ^ d`
elements. -/
def _root_.Cryptix.CertiFRI.Stark.Profile.numericOk (P : Profile) (p d : Nat) (sys : System F D) :
    Bool :=
  Admissible.numericOk p d P.listSize P.bounds sys

/-- **The opening check** of a system, for an extension of degree `d`: no
committed matrix is wider than `2 ^ 32` columns, a shard has at most `2 ^ 32`
opening points at one height, and no trace is taller than `2 ^ 32` rows. These
bound the number of tensor-batching challenges, which the opening bound of the
unique-decoding regime counts. -/
def openingOk (d : Nat) (sys : System F D) : Bool :=
  decide (maxWidthBound sys d ≤ 2 ^ 32) && decide (maxOpeningsBound sys ≤ 2 ^ 32) &&
    decide (sys.maxLogDegree ≤ 32)

/-- **The numeric check of the pinned batch verifier** of a system and size
bounds, over an extension with `p ^ d` elements and Johnson balls of at most
`L` tuples:

* the constraint round: `L · (constraintBound − 1)` points;
* the out-of-domain round: `L · zetaBound + cosetBound` points;
* the round of the pinning point `z₀`: `(L (L − 1) / 2) · rows` points;
* the two lookup rounds, after pinning those of unique decoding:
  `2 · rowItemBound` and `2 · rowItemBound · lenBound` points;

each within `(3 / 4) / 2 ^ 128`; and every number the bounds allow is below
`p`. The rounds of `z₀` and of the lookups read the row budgets of the bounds,
which the pinned byte-level verifier enforces on the headers of every batch
(`rowBudgetOk`). The verifier does not run this check: it is a check on a key
and a profile, which whoever accepts the key for the profile must run, once
per key, before relying on the pinned soundness theorems (as for
`mainWidthOk` and `System.admissible`). -/
def pinningOk (p d L : Nat) (B : BatchBounds) (sys : System F D) : Bool :=
  securityOk p d (L * (constraintBound sys d - 1)) &&
    securityOk p d (L * zetaBound sys + cosetBound sys) &&
    securityOk p d (L * (L - 1) / 2 * B.rows) &&
    securityOk p d (2 * rowItemBound B) &&
    securityOk p d (2 * rowItemBound B * lenBound sys B) &&
    decide (boundsMax sys B < p)

/-- Every circuit of the system has a main column, so that a shard of the pinned
verifier always has a value claimed at `z₀`. -/
def mainWidthOk (sys : System F D) : Bool :=
  sys.circuits.all fun c => decide (0 < c.mainWidth)

/-- **One circuit and one shard**: the system has exactly one circuit and the
size bounds allow one shard. Lookup balance in the Johnson regime is proved
for this case only, where the stage-1 Johnson ball has at most `L` tuples. -/
def singleOk (B : BatchBounds) (sys : System F D) : Bool :=
  sys.circuits.size == 1 && B.shards == 1

/-! ## The size bounds of a batch -/

/-- The preamble of a batch is within the size bounds: few enough shards,
claims and messages, none of them too long. -/
def preambleCoveredOk (B : BatchBounds) (pre : BatchPreamble F D) : Bool :=
  decide (pre.headers.size ≤ B.shards) &&
    (pre.headers.all fun h =>
      decide (h.claims.size ≤ B.claims) && h.claims.all fun c => decide (c.size ≤ B.len)) &&
    decide (pre.messages.size ≤ B.messages) &&
    pre.messages.all fun m => decide (m.args.size ≤ B.len)

/-- A batch proof is within the size bounds. Only its preamble is read. -/
def batchCoveredOk {EF InputProof CommitProof : Type} (B : BatchBounds)
    (a : BatchProof F EF D InputProof CommitProof) : Bool :=
  preambleCoveredOk B a.preamble

/-- The circuit at position `ci` has a fixed trace: a position under the
commitment to the fixed traces, or a nonzero fixed-trace height. -/
def hasFixed (sys : System F D) (ci : Nat) : Bool :=
  (sys.preprocessedIndices.getD ci none).isSome ||
    (sys.circuits.getD ci default).preprocessedHeight != 0

/-- **Every shard activates every circuit with a fixed trace.** The verifier
of this library, like multi-stark's, accepts a shard in which such a circuit
is inactive; its fixed trace is then opened at one point and constrains
nothing. Some deployments forbid it. Only the preamble is read. -/
def fixedActiveOk (sys : System F D) (pre : BatchPreamble F D) : Bool :=
  pre.headers.all fun h =>
    (List.range sys.circuits.size).all fun ci => h.active.getD ci false || !hasFixed sys ci

/-! ## The checks on the verifying key -/

/-- Every circuit without a fixed trace has fixed-trace width zero. Positions
past the last circuit read the default circuit, which has width zero. -/
def fixedOk (sys : System F D) : Bool :=
  (List.range sys.circuits.size).all fun ci =>
    !(sys.preprocessedIndices.getD ci none).isNone ||
      (sys.circuits.getD ci default).preprocessedWidth == 0

/-- No fixed trace is taller than the largest trace the system supports. -/
def heightOk (sys : System F D) : Bool :=
  (List.range sys.circuits.size).all fun ci =>
    decide (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ sys.maxLogDegree)

/-- The node reads neither a column of the lookup trace nor a public value. -/
def nodeIsPlain : Node F → Bool
  | .var col => col.source != .stage2
  | .pub _ => false
  | _ => true

/-- The length of the longest prefix of `nodes` whose nodes are all plain
(`nodeIsPlain`). -/
def plainPrefixLen (nodes : Array (Node F)) : Nat :=
  go 0
where
  /-- The prefix length, scanning from position `i`. -/
  go (i : Nat) : Nat :=
    if h : i < nodes.size then
      if nodeIsPlain nodes[i] then go (i + 1) else i
    else
      nodes.size
  termination_by nodes.size - i

/-- The lookups of the circuit read only nodes of its longest plain prefix:
the multiplicity and every argument of every lookup. -/
def circuitLookupsPlainOk (c : Circuit F) : Bool :=
  let k := plainPrefixLen c.graph.nodes
  c.graph.lookups.all fun l =>
    decide (l.multiplicity < k) && l.args.all fun a => decide (a < k)

/-- Every circuit of the system passes `circuitLookupsPlainOk`. -/
def lookupsPlainOk (sys : System F D) : Bool :=
  sys.circuits.all circuitLookupsPlainOk

/-- **The checks on a verifying key alone**: `fixedOk`, `heightOk` and
`lookupsPlainOk`. -/
def _root_.Cryptix.CertiFRI.Stark.System.admissible (sys : System F D) : Bool :=
  fixedOk sys && heightOk sys && lookupsPlainOk sys

/-! ## What the checks say -/

/-- What the numeric check says, in terms of the bounds of this file. -/
theorem numericOk_spec {p d L : Nat} {B : BatchBounds} {sys : System F D}
    (h : numericOk p d L B sys = true) :
    4 * 2 ^ 128 * (L * (constraintBound sys d - 1)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * zetaBound sys + cosetBound sys) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * (2 * itemBound sys B)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * p ^ d ∧
      boundsMax sys B < p := by
  simp only [numericOk, securityOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hC, hZ⟩, h0⟩, h1⟩, hp⟩ := h
  exact ⟨hC, hZ, h0, h1, hp⟩

/-- Every number the size bounds allow is at most `boundsMax`. -/
theorem le_boundsMax (sys : System F D) (B : BatchBounds) :
    sys.circuits.size ≤ boundsMax sys B ∧ sys.maxLogDegree ≤ boundsMax sys B ∧
      B.shards ≤ boundsMax sys B ∧ B.claims ≤ boundsMax sys B ∧
      B.messages ≤ boundsMax sys B ∧ B.len ≤ boundsMax sys B := by
  simp only [boundsMax]
  omega

/-- What the coverage check of a preamble says. -/
theorem preambleCoveredOk_spec {B : BatchBounds} {pre : BatchPreamble F D}
    (h : preambleCoveredOk B pre = true) :
    pre.headers.size ≤ B.shards ∧
      (∀ hdr ∈ pre.headers, hdr.claims.size ≤ B.claims ∧ ∀ c ∈ hdr.claims, c.size ≤ B.len) ∧
      pre.messages.size ≤ B.messages ∧
      ∀ m ∈ pre.messages, m.args.size ≤ B.len := by
  simp only [preambleCoveredOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hh⟩, hm⟩, hl⟩ := h
  refine ⟨hs, ?_, hm, ?_⟩
  · intro hdr hmem
    have hc := Array.all_eq_true_iff_forall_mem.mp hh hdr hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, fun c hcm => of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp hc.2 c hcm)⟩
  · intro m hmem
    exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp hl m hmem)

/-- What the coverage check of a batch proof says. -/
theorem batchCoveredOk_spec {EF InputProof CommitProof : Type} {B : BatchBounds}
    {a : BatchProof F EF D InputProof CommitProof} (h : batchCoveredOk B a = true) :
    a.preamble.headers.size ≤ B.shards ∧
      (∀ hdr ∈ a.preamble.headers,
        hdr.claims.size ≤ B.claims ∧ ∀ c ∈ hdr.claims, c.size ≤ B.len) ∧
      a.preamble.messages.size ≤ B.messages ∧
      ∀ m ∈ a.preamble.messages, m.args.size ≤ B.len :=
  preambleCoveredOk_spec h

/-- What the opening check says. -/
theorem openingOk_spec {d : Nat} {sys : System F D} (h : openingOk d sys = true) :
    maxWidthBound sys d ≤ 2 ^ 32 ∧ maxOpeningsBound sys ≤ 2 ^ 32 ∧ sys.maxLogDegree ≤ 32 := by
  simp only [openingOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- What the check of one circuit and one shard says. -/
theorem singleOk_spec {B : BatchBounds} {sys : System F D} (h : singleOk B sys = true) :
    sys.circuits.size = 1 ∧ B.shards = 1 := by
  simp only [singleOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- What the pinning check says, in terms of the bounds of this file. -/
theorem pinningOk_spec {p d L : Nat} {B : BatchBounds} {sys : System F D}
    (h : pinningOk p d L B sys = true) :
    4 * 2 ^ 128 * (L * (constraintBound sys d - 1)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * zetaBound sys + cosetBound sys) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * (L - 1) / 2 * B.rows) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (2 * rowItemBound B) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * p ^ d ∧
      boundsMax sys B < p := by
  simp only [pinningOk, securityOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hC, hZ⟩, hpin⟩, hβ⟩, hγ⟩, hp⟩ := h
  exact ⟨hC, hZ, hpin, hβ, hγ, hp⟩

/-- What the row-budget check says: every log trace height of every header is
supported, and the two weighted sums of the trace heights are within the
budgets. -/
theorem rowBudgetOk_spec {sys : System F D} {B : BatchBounds} {pre : BatchPreamble F D}
    (h : rowBudgetOk sys B pre = true) :
    (∀ hdr ∈ pre.headers, ∀ k ∈ hdr.logDegrees, k ≤ sys.maxLogDegree) ∧
      preambleRows (fun _ => 1) sys pre ≤ B.rows ∧
      preambleRows (fun c => c.graph.lookups.size) sys pre ≤ B.lookupRows := by
  simp only [rowBudgetOk, logDegreesOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlog, hr⟩, hl⟩ := h
  refine ⟨fun hdr hh k hk => ?_, hr, hl⟩
  exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp
    (Array.all_eq_true_iff_forall_mem.mp hlog hdr hh) k hk)

/-- What the main-width check says. -/
theorem mainWidthOk_spec {sys : System F D} (h : mainWidthOk sys = true) :
    ∀ c ∈ sys.circuits, 0 < c.mainWidth := by
  intro c hc
  unfold mainWidthOk at h
  rw [Array.all_eq_true] at h
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hc
  simpa using h i hi

/-- What the check of active fixed traces says: in every shard, every circuit
with a fixed trace is active. -/
theorem fixedActiveOk_spec {sys : System F D} {pre : BatchPreamble F D}
    (h : fixedActiveOk sys pre = true) :
    ∀ hdr ∈ pre.headers, ∀ ci < sys.circuits.size,
      ((sys.preprocessedIndices.getD ci none).isSome ∨
          (sys.circuits.getD ci default).preprocessedHeight ≠ 0) →
        hdr.active.getD ci false = true := by
  intro hdr hmem ci hci hfix
  have hc := List.all_eq_true.mp (Array.all_eq_true_iff_forall_mem.mp h hdr hmem) ci
    (List.mem_range.mpr hci)
  have hf : hasFixed sys ci = true := by
    simp only [hasFixed, Bool.or_eq_true, bne_iff_ne, ne_eq]
    exact hfix
  simpa [hf] using hc

/-- The default circuit, read past the last circuit, has no fixed trace. -/
private theorem default_circuit_preprocessed :
    (default : Circuit F).preprocessedWidth = 0 ∧ (default : Circuit F).preprocessedHeight = 0 :=
  ⟨rfl, rfl⟩

/-- Reading past the end of an array gives the default. -/
private theorem getD_of_size_le {α : Type} (a : Array α) (v : α) {i : Nat} (hi : a.size ≤ i) :
    a.getD i v = v := by
  simp only [Array.getD, Nat.not_lt.mpr hi, dite_false]

/-- What `fixedOk` says: the proposition `System.FixedOk` of the proofs. -/
theorem fixedOk_spec {sys : System F D} (h : fixedOk sys = true) :
    ∀ ci, (sys.preprocessedIndices.getD ci none).isNone →
      (sys.circuits.getD ci default).preprocessedWidth = 0 := by
  intro ci hnone
  by_cases hci : ci < sys.circuits.size
  · have hc := List.all_eq_true.mp h ci (List.mem_range.mpr hci)
    simp only [hnone, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
    exact hc
  · rw [getD_of_size_le _ _ (Nat.le_of_not_lt hci)]
    exact default_circuit_preprocessed.1

/-- What `heightOk` says: the proposition `System.HeightOk` of the proofs. -/
theorem heightOk_spec {sys : System F D} (h : heightOk sys = true) :
    ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ sys.maxLogDegree := by
  intro ci
  by_cases hci : ci < sys.circuits.size
  · exact of_decide_eq_true (List.all_eq_true.mp h ci (List.mem_range.mpr hci))
  · rw [getD_of_size_le _ _ (Nat.le_of_not_lt hci), default_circuit_preprocessed.2,
      Nat.log2_zero]
    exact Nat.zero_le _

private theorem plainPrefixLen_go_le (nodes : Array (Node F)) (i : Nat) :
    plainPrefixLen.go nodes i ≤ nodes.size := by
  unfold plainPrefixLen.go
  split
  · next h =>
    split
    · exact plainPrefixLen_go_le nodes (i + 1)
    · exact Nat.le_of_lt h
  · exact Nat.le_refl _
termination_by nodes.size - i

private theorem plainPrefixLen_go_plain (nodes : Array (Node F)) (i : Nat)
    (hpre : ∀ j < i, ∀ node, nodes[j]? = some node → nodeIsPlain node = true) :
    ∀ j < plainPrefixLen.go nodes i, ∀ node, nodes[j]? = some node →
      nodeIsPlain node = true := by
  unfold plainPrefixLen.go
  split
  · next h =>
    split
    · next hp =>
      refine plainPrefixLen_go_plain nodes (i + 1) fun j hj node hnode => ?_
      if hlt : j < i then
        exact hpre j hlt node hnode
      else
        have heq : j = i := by omega
        subst heq
        rw [Array.getElem?_eq_getElem h, Option.some.injEq] at hnode
        subst hnode
        exact hp
    · exact hpre
  · intro j hj node hnode
    exact hpre j (by omega) node hnode
termination_by nodes.size - i

/-- The longest plain prefix is no longer than the graph. -/
theorem plainPrefixLen_le (nodes : Array (Node F)) : plainPrefixLen nodes ≤ nodes.size :=
  plainPrefixLen_go_le nodes 0

/-- Every node of the longest plain prefix is plain. -/
theorem plainPrefixLen_isPlain (nodes : Array (Node F)) :
    ∀ i < plainPrefixLen nodes, ∀ node, nodes[i]? = some node → nodeIsPlain node = true :=
  plainPrefixLen_go_plain nodes 0 fun _ h => absurd h (Nat.not_lt_zero _)

/-- What `circuitLookupsPlainOk` says: a prefix of plain nodes holds the
multiplicities and the arguments of all lookups. -/
theorem circuitLookupsPlainOk_spec {c : Circuit F} (h : circuitLookupsPlainOk c = true) :
    ∃ k, k ≤ c.graph.nodes.size ∧
      (∀ i < k, ∀ node, c.graph.nodes[i]? = some node → nodeIsPlain node = true) ∧
      ∀ l ∈ c.graph.lookups, l.multiplicity < k ∧ ∀ a ∈ l.args, a < k := by
  unfold circuitLookupsPlainOk at h
  refine ⟨plainPrefixLen c.graph.nodes, plainPrefixLen_le c.graph.nodes,
    plainPrefixLen_isPlain c.graph.nodes, ?_⟩
  intro l hl
  have hmem := Array.all_eq_true_iff_forall_mem.mp h l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
  exact ⟨hmem.1, fun a ha => of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp hmem.2 a ha)⟩

/-- What `lookupsPlainOk` says, circuit by circuit. -/
theorem lookupsPlainOk_spec {sys : System F D} (h : lookupsPlainOk sys = true) :
    ∀ c ∈ sys.circuits, circuitLookupsPlainOk c = true :=
  fun c hc => Array.all_eq_true_iff_forall_mem.mp h c hc

/-- The three checks `System.admissible` consists of. -/
theorem admissible_spec {sys : System F D} (h : sys.admissible = true) :
    fixedOk sys = true ∧ heightOk sys = true ∧ lookupsPlainOk sys = true := by
  simp only [System.admissible, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end Admissible

end Cryptix.CertiFRI.Stark
