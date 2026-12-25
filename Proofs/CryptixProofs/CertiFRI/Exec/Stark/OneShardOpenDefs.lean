import CryptixProofs.CertiFRI.Exec.Stark.StateTensorJohnsonLogup

/-!
# Opening-selected members of the shard ball: definitions

In the Johnson regime the committed words of a shard are close to a list of at most `L` tuples of
polynomials (`InShardBall`, `Exec/Stark/JohnsonShardBall.lean`). The verifier without stage-1
pinning reads, for every committed column, its value at the out-of-domain point `ζ` (and at the
successor of `ζ` on the trace domain, for the fixed, main and lookup columns). These openings
select members of the list: `OpensTo` says that a tuple of the ball takes the opened values.

The state function `sdoomedTensorJ1O` refines the single-shard Johnson state function
`sdoomedTensorJ1L` (`Exec/Stark/StateTensorJohnsonLogup.lean`) member by member:

* the constraint and `α` rounds are charged for every member of the ball separately: a member
  that fails a constraint has a non-zero folded constraint at `α`, and then a member of the ball
  with quotients that extends it fails the identity at `ζ` (`CFailMem`, `AFailMem`, `ZFailMem`);
  the union over the at most `L` members gives the same error as the universal form;
* at `ζ`, two distinct members of the stage-1 ball (fixed and main columns) differ at `ζ`
  (`ZetaSeparates01`); this costs at most `L ^ 2 · 2 ^ maxLogDegree / |K|`;
* the opening protocol is in its doomed state whatever the constraint rounds did.

In a good log an accepted shard then has a member of the ball that opens to the proof's values,
every such member satisfies the constraints and has balanced lookups, and its stage-1 projection
is the only member of the stage-1 ball with its values at `ζ` (`SingleShardOpenJ`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D]

/-! ## Opening to the values of a proof -/

section Opens

variable (M : StarkModel F EF K) (sys : System F D)

/-- **The tuple `W` takes the values opened in `proof` at `ζ`**: for every active circuit, the
fixed, main and lookup columns of `W` take at `ζ` and at its successor on the trace domain the
rows the proof opens for them, and the quotient columns take at `ζ` the opened quotient row. -/
def OpensTo {InputProof CommitProof : Type} (active : Array Bool) (logDegrees : Array ℕ)
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF)
    (W : ShardTuple sys active (fun c => w12 c + qwOf M c) K) : Prop :=
  ∀ i : Fin (activeIndices active).length,
    (∀ (p : ℕ) (x : EF),
      [ζ, nextPoint (F := F) (logDegrees.getD i.val 0) ζ][p]? = some x →
      ((preprocessedRows sys proof (activeIndices active)[i]).map
          fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := (sys.circuits.getD (activeIndices active)[i] default).preprocessedWidth)
          fun j => ((colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (W i)).pre j.val).eval
              (M.ext.toModel x)) ∧
    (∀ (p : ℕ) (x : EF),
      [ζ, nextPoint (F := F) (logDegrees.getD i.val 0) ζ][p]? = some x →
      ((proof.stage1Opened.getD i.val #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := (sys.circuits.getD (activeIndices active)[i] default).mainWidth)
          fun j => ((colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (W i)).main j.val).eval
              (M.ext.toModel x)) ∧
    (∀ (p : ℕ) (x : EF),
      [ζ, nextPoint (F := F) (logDegrees.getD i.val 0) ζ][p]? = some x →
      ((proof.stage2Opened.getD i.val #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := (sys.circuits.getD (activeIndices active)[i] default).stage2Width)
          fun j => ((colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (W i)).stage2
              j.val).eval (M.ext.toModel x)) ∧
    (∀ j < (sys.circuits.getD (activeIndices active)[i] default).quotientDegree * M.extData.d,
      (((proof.quotientOpened.getD i.val #[]).getD 0 #[]).map M.ext.toModel).getD j 0 =
        ((colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
          (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (W i)).quotient j).eval
            (M.ext.toModel ζ))

/-- **Distinct members of the stage-1 ball differ at `z`**: two tuples of `pre` and `main`
columns in the shard ball that take the same values at `z` in every coordinate are equal. -/
def ZetaSeparates01 (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 : D) (z : K) : Prop :=
  ∀ U U' : ShardTuple sys active w01 K,
    InShardBall M sys com active logDegrees stage1 default default θ w01 U →
    InShardBall M sys com active logDegrees stage1 default default θ w01 U' →
    (∀ i j, (U i j).eval z = (U' i j).eval z) → U = U'

end Opens

/-! ## Failures of one member of the ball -/

section Members

variable (M : StarkModel F EF K) (sys : System F D)

/-- The `w12` tuple `V` fails some constraint of some active circuit of the shard `v`. -/
def ShardView.CFailMem (v : ShardView F EF D K) (V : ShardTuple sys v.hdr.active w12 K) : Prop :=
  ∃ i : Fin (activeIndices v.hdr.active).length,
    CircCFail M sys v.hdr.logDegrees v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)
      ((activeIndices v.hdr.active)[i], i.val)
      (colsOfTuple (sys.circuits.getD (activeIndices v.hdr.active)[i] default)
        (qwOf M (sys.circuits.getD (activeIndices v.hdr.active)[i] default)) (V i))

/-- The `w12` tuple `V` has a non-zero `α`-folded constraint for some active circuit. -/
def ShardView.AFailMem (v : ShardView F EF D K) (V : ShardTuple sys v.hdr.active w12 K) : Prop :=
  ∃ i : Fin (activeIndices v.hdr.active).length,
    CircAFail M sys v.hdr.logDegrees v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)
      ((activeIndices v.hdr.active)[i], i.val)
      (colsOfTuple (sys.circuits.getD (activeIndices v.hdr.active)[i] default)
        (qwOf M (sys.circuits.getD (activeIndices v.hdr.active)[i] default)) (V i)) v.α

/-- The `w12 + qw` tuple `W` fails the identity at `ζ` for some active circuit. -/
def ShardView.ZFailMem (v : ShardView F EF D K)
    (W : ShardTuple sys v.hdr.active (fun c => w12 c + qwOf M c) K) : Prop :=
  ∃ i : Fin (activeIndices v.hdr.active).length,
    CircZFail M sys v.hdr.logDegrees v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)
      ((activeIndices v.hdr.active)[i], i.val)
      (colsOfTuple (sys.circuits.getD (activeIndices v.hdr.active)[i] default)
        (qwOf M (sys.circuits.getD (activeIndices v.hdr.active)[i] default)) (W i)) v.α v.ζ

end Members

/-! ## The state functions -/

section State

variable [DecidableEq D] {fslots slots width : ℕ}

/-- The constraint rounds of a shard, member by member, the separation of the stage-1 ball at
`ζ`, and the opening protocol (binary folding). -/
def shardDoomedTensorOpen {M : StarkModel F EF K} {sys : System F D} (θ : ℝ)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    {v : ShardView F EF D K} (hs : SupportedJ M sys v) : Prop :=
  (msgs.length = 3 → ∀ V : ShardTuple sys v.hdr.active w12 K,
      InShardBall M sys (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
        v.hdr.stage1Commit v.stage2 v.quot θ w12 V →
      v.CFailMem M sys V → v.AFailMem M sys V) ∧
  (4 ≤ msgs.length →
    (∀ W : ShardTuple sys v.hdr.active (fun c => w12 c + qwOf M c) K,
      InShardBall M sys (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
        v.hdr.stage1Commit v.stage2 v.quot θ (fun c => w12 c + qwOf M c) W →
      v.CFailMem M sys (projShard12 M sys W) → v.ZFailMem M sys W) ∧
    v.Off M sys ∧
    ZetaSeparates01 M sys θ (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
      v.hdr.stage1Commit v.ζ ∧
    (5 ≤ msgs.length → PcsDoomedTensorJointJ θ msgs chals hs))

/-- The same, with the multi-arity opening protocol. -/
def shardDoomedTensorMultiOpen {M : StarkModel F EF K} {sys : System F D} (θ : ℝ)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    {v : ShardView F EF D K} (hs : SupportedJ M sys v) (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  (msgs.length = 3 → ∀ V : ShardTuple sys v.hdr.active w12 K,
      InShardBall M sys (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
        v.hdr.stage1Commit v.stage2 v.quot θ w12 V →
      v.CFailMem M sys V → v.AFailMem M sys V) ∧
  (4 ≤ msgs.length →
    (∀ W : ShardTuple sys v.hdr.active (fun c => w12 c + qwOf M c) K,
      InShardBall M sys (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
        v.hdr.stage1Commit v.stage2 v.quot θ (fun c => w12 c + qwOf M c) W →
      v.CFailMem M sys (projShard12 M sys W) → v.ZFailMem M sys W) ∧
    v.Off M sys ∧
    ZetaSeparates01 M sys θ (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
      v.hdr.stage1Commit v.ζ ∧
    (5 ≤ msgs.length → PcsDoomedTensorMultiJointJ θ msgs chals hs hcap))

/-- **The single-shard state function with selection by the openings (binary folding).** -/
def sdoomedTensorJ1O (M : StarkModel F EF K) (sys : System F D) (V : Variant F EF D) (θ : ℝ)
    (B : Bounds) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    SingleShardBalDoomed M sys θ msgs chals pre ∧
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedJ M sys (tViewOf M msgs chals hdr), shardDoomedTensorOpen θ msgs chals hs)

/-- **The single-shard state function with selection by the openings (multi-arity folding).** -/
def sdoomedTensorMultiJ1O (M : StarkModel F EF K) (sys : System F D)
    (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (θ : ℝ) (B : Bounds)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    SingleShardBalDoomed M sys θ msgs chals pre ∧
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedJ M sys (tViewOf M msgs chals hdr),
        shardDoomedTensorMultiOpen θ msgs chals hs hcap)

/-- **The round errors of `sdoomedTensorJ1O`**: those of `roundErrJ1`, with the separation of the
stage-1 ball at `ζ` added in round `3`. -/
noncomputable def roundErrJ1O [Fintype K] (M : StarkModel F EF K) (sys : System F D)
    (B : Bounds) (L : ℕ) (εpcs : ℝ) (i : ℕ) : ℝ :=
  roundErrJ1 M sys B L εpcs i +
    if i = 3 then L * (L * (((2 ^ sys.maxLogDegree : ℕ) : ℝ) / Fintype.card K)) else 0

end State

/-! ## What a good log gives for an accepted shard -/

section Open

variable (M : StarkModel F EF K) (sys : System F D)

/-- **The selection by the openings in a shard**, for the committed rows `com`, the header `hdr`,
a proof of the shard and the out-of-domain point `ζ`, at the challenges `β`, `γ` and the lookup
sums `acc0`, `accs`:

1. some member of the shard ball with quotients opens to the values of the proof at `ζ`;
2. every such member satisfies every constraint of every active circuit and has its lookup
   messages, with the claims and messages of `pre`, balanced in the field;
3. distinct members of the stage-1 ball differ at `ζ`. -/
def SingleShardOpenJ {InputProof CommitProof : Type} (θ : ℝ) (com : Compiled.Committed K D)
    (pre : BatchPreamble F D) (hdr : ShardHeader F D)
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) (β γ acc0 : K) (accs : Array K) :
    Prop :=
  (∃ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit proof.stage2Commit
        proof.quotientCommit θ (fun c => w12 c + qwOf M c) W ∧
      OpensTo M sys hdr.active hdr.logDegrees proof ζ W) ∧
  (∀ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit proof.stage2Commit
        proof.quotientCommit θ (fun c => w12 c + qwOf M c) W →
      OpensTo M sys hdr.active hdr.logDegrees proof ζ W →
      (∀ i : Fin (activeIndices hdr.active).length,
        ¬ CircCFail M sys hdr.logDegrees β γ acc0 accs ((activeIndices hdr.active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices hdr.active)[i] default))
            (projShard12 M sys W i))) ∧
      Balanced (allTupleItems M sys pre hdr (projShard01 sys (projShard12 M sys W)))) ∧
  ZetaSeparates01 M sys θ com hdr.active hdr.logDegrees hdr.stage1Commit (M.ext.toModel ζ)

end Open

end Cryptix.CertiFRI.Exec.Stark
