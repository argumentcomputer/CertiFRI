import CryptixProofs.CertiFRI.Exec.Stark.FixedKeyZk
import CryptixProofs.CertiFRI.Exec.Stark.FixedFamily
import CryptixProofs.CertiFRI.P3.VerifyBytesZkNoFixed

/-!
# The one-shard hiding verifier for a key generated from fixed traces

The ideal soundness theorems of the hiding batch verifier
(`Exec/Stark/SoundnessBatchZkSq.lean`) are stated for one system. For a hiding key generated from
fixed traces `T` the system is `sys.withFixedCommit d`, `d` the root of the salted tree of the
low-degree extensions of `T` (`fixedTreeZk`, `Exec/Stark/FixedKeyZk.lean`) under the oracle. This
file bounds the bad-log probability of all these systems at once, charging the round error to the
squeeze queries, defines the experiment of the verifier with the computation of the root, and
proves the one-shard statement with the fixed columns tied to `T`.

## Main definitions

* `sdoomedZkFam`: the one-shard hiding state functions of the systems `sys.withFixedCommit d`, on
  unsalted readings, with the events of the hiding check.
* `tensorFixedAcceptsZk`, `batchExperimentFixedZk`: the verifier for an attempt `(d, a)` (the
  root check of `d` against the salted tree, and the hiding batch verifier for
  `sys.withFixedCommit d`), and its experiment.
* `OneShardStatementHoldsFieldFixedZk`: `OneShardStatementHoldsFieldZk` with, for every active
  circuit with a fixed trace, the fixed coordinates of its tuple equal to the interpolants of the
  columns of its fixed trace in `T`; `OneShardStatementHoldsFieldPlainFixedZk`: the plain form.

## Main results

* `keyedFamily_sdoomedZkFam`: the family is keyed by the digest that the first message carries
  (`fixedKeyOf`).
* `prob_not_goodLogZkFam_le_sq`: a log bad for the conjunction of the family has probability at
  most `Ns * εmax + 3 * N ^ 2 / (2 |D|)` for a computation of `N` queries, `Ns` of them squeeze
  queries.
* `queryBound_batchExperimentFixedZk`, `queryBoundOn_batchExperimentFixedZk`: the queries of the
  experiment; the root computation makes no squeeze query.
* `soundness_fixedZk_sq`: **the probability that the hiding verifier accepts an attempt `(d, a)`
  of one shard within the bounds whose preamble does not satisfy
  `OneShardStatementHoldsFieldFixedZk` is at most
  `(Qs + S · shardQ) · εmax + 3 (Q + S · shardQ + fixedRootQueriesZk) ^ 2 / (2 |D|)`.**

## Proof

The state functions are keyed by the first message, so one bad-log bound covers every digest
(`hstep_doomedAll`), and a log good for the conjunction is good for the member `d`
(`goodLogSponge_of_doomedAll`). In a good log the deterministic theorem of one system
(`verifyBatchTensorMultiArityPrunedSpongeJ1Zk_good`) gives a tuple of the hiding ball satisfying the
constraints of the hiding check with balanced lookup messages. The root computation leaves the
salted tree of `T` known to the log with root `d`, and the log has no collision, so the fixed
coordinates of the tuple are the interpolants of `T` (`inShardBallZk_fixed_eq_fixedInterp`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

/-! ## The statements -/

section Statement

/-- **The statement of a one-shard hiding batch for a key generated from the fixed traces `T`,
with lookup balance in the field.** The preamble has a single header `hdr`; there is one tuple of
polynomials per active circuit, with one coordinate per fixed, main and stage-2 column of the
circuit, of degree at most `2 ^ (k + 1)` for a trace of `2 ^ k` rows, such that for a circuit with
a fixed trace its fixed coordinates are the interpolants of the columns of its fixed trace in
`T`; at some lookup challenges and accumulators every zero of the graph of every active circuit
vanishes on every row of its trace; and the lookup messages of the fixed and main coordinates,
with the claims of the shard and the messages of the batch, are balanced in the field. -/
def OneShardStatementHoldsFieldFixedZk {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
    [DecidableEq F] [DecidableEq EF] (M : StarkModel F EF K) (sys : System F D)
    (T : FixedTrace F) (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ (V : ShardTuple sys hdr.active w12 K) (β γ acc0 : K) (accs : Array K),
      (∀ i j, (V i j).degree < (2 ^ (hdr.logDegrees.getD i.val 0 + 1) + 1 : ℕ)) ∧
      (∀ i : Fin (activeIndices hdr.active).length,
        (sys.preprocessedIndices.getD (activeIndices hdr.active)[i] none).isSome →
        ∀ j : Fin (w12 (sys.circuits.getD (activeIndices hdr.active)[i] default)),
          (j : ℕ) < (sys.circuits.getD (activeIndices hdr.active)[i] default).preprocessedWidth →
            V i j = fixedInterp M T (activeIndices hdr.active)[i] j) ∧
      (∀ (i : Fin (activeIndices hdr.active).length) (r : ℕ),
        r < 2 ^ hdr.logDegrees.getD i.val 0 →
        ∀ z ∈ (sys.circuits.getD (activeIndices hdr.active)[i] default).graph.zeros,
          (sweep M.base.toModel
            (sys.circuits.getD (activeIndices hdr.active)[i] default).graph.nodes
            (pointRow (sys.circuits.getD (activeIndices hdr.active)[i] default)
              (2 ^ hdr.logDegrees.getD i.val 0) (M.gen (hdr.logDegrees.getD i.val 0))
              (colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default) 0 (V i))
              (shardPublics M β γ acc0 accs i.val)
              (M.gen (hdr.logDegrees.getD i.val 0) ^ r))).getD z 0 = 0) ∧
      Cryptix.CertiFRI.Stark.Model.Balanced (allTupleItems M sys pre hdr (projShard01 sys V))

/-- **The plain statement of a one-shard hiding batch for a key generated from `T`**:
`OneShardStatementHoldsFieldFixedZk` with every zero vanishing on every row of the fixed and main
coordinates alone, evaluated without lookup trace, public values or challenges. -/
def OneShardStatementHoldsFieldPlainFixedZk {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
    [DecidableEq F] [DecidableEq EF] (M : StarkModel F EF K) (sys : System F D)
    (T : FixedTrace F) (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ V : ShardTuple sys hdr.active w12 K,
      (∀ i j, (V i j).degree < (2 ^ (hdr.logDegrees.getD i.val 0 + 1) + 1 : ℕ)) ∧
      (∀ i : Fin (activeIndices hdr.active).length,
        (sys.preprocessedIndices.getD (activeIndices hdr.active)[i] none).isSome →
        ∀ j : Fin (w12 (sys.circuits.getD (activeIndices hdr.active)[i] default)),
          (j : ℕ) < (sys.circuits.getD (activeIndices hdr.active)[i] default).preprocessedWidth →
            V i j = fixedInterp M T (activeIndices hdr.active)[i] j) ∧
      (∀ (i : Fin (activeIndices hdr.active).length) (r : ℕ),
        r < 2 ^ hdr.logDegrees.getD i.val 0 →
        ∀ z ∈ (sys.circuits.getD (activeIndices hdr.active)[i] default).graph.zeros,
          (sweep M.base.toModel
            (sys.circuits.getD (activeIndices hdr.active)[i] default).graph.nodes
            (pointRow (sys.circuits.getD (activeIndices hdr.active)[i] default)
              (2 ^ hdr.logDegrees.getD i.val 0) (M.gen (hdr.logDegrees.getD i.val 0))
              { pre := (colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default) 0
                  (projTuple1 _ (V i))).pre
                main := (colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default) 0
                  (projTuple1 _ (V i))).main
                stage2 := fun _ => 0
                quotient := fun _ => 0 }
              #[] (M.gen (hdr.logDegrees.getD i.val 0) ^ r))).getD z 0 = 0) ∧
      Cryptix.CertiFRI.Stark.Model.Balanced (allTupleItems M sys pre hdr (projShard01 sys V))

/-- The statement for a generated key implies the statement without the tie to `T`. -/
theorem OneShardStatementHoldsFieldFixedZk.toField {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
    [DecidableEq F] [DecidableEq EF] {M : StarkModel F EF K} {sys : System F D}
    {T : FixedTrace F} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsFieldFixedZk M sys T pre) :
    OneShardStatementHoldsFieldZk M sys pre := by
  obtain ⟨hdr, hhdr, V, β, γ, acc0, accs, hdeg, -, hzero, hbal⟩ := h
  exact ⟨hdr, hhdr, V, β, γ, acc0, accs, hdeg, hzero, hbal⟩

/-- **For plain zeros, the statement of a one-shard hiding batch for a generated key enforces every
zero on every row of the fixed and main coordinates**, without challenges. -/
theorem OneShardStatementHoldsFieldFixedZk.plain {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
    [DecidableEq F] [DecidableEq EF] {M : StarkModel F EF K} {sys : System F D}
    {T : FixedTrace F} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsFieldFixedZk M sys T pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) :
    OneShardStatementHoldsFieldPlainFixedZk M sys T pre := by
  obtain ⟨hdr, hhdr, V, β, γ, acc0, accs, hdeg, hfix, hzero, hbal⟩ := h
  refine ⟨hdr, hhdr, V, hdeg, hfix, fun i r hr z hz => ?_, hbal⟩
  obtain ⟨k, hnodes, hzeros⟩ :=
    Admissible.constraintsPlainOk_sound_getD hplainC (activeIndices hdr.active)[i]
  have hzk := hzeros z hz
  obtain ⟨hpre, hmain⟩ := colsOfTuple_projTuple1
    (sys.circuits.getD (activeIndices hdr.active)[i] default) 0 0 (V i)
  refine (getD_sweep_congr_of_plain _ _ k hnodes ?_ hzk).trans (hzero i r hr z hz)
  exact ⟨by simp only [pointRow, hpre], by simp only [pointRow, hpre],
    by simp only [pointRow, hmain], by simp only [pointRow, hmain], rfl, rfl, rfl⟩

end Statement

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## The keyed family of the hiding state functions -/

section Family

variable (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)
  (hcap : 0 < sys.fri.maxLogArity) (sw : ℕ) (θ : ℝ) (B : Bounds) (N : ℕ)

/-- **The one-shard hiding state functions of the systems `sys.withFixedCommit d`**, on unsalted
readings, with the events of the hiding check of each system. -/
def sdoomedZkFam (d : D) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedTensorMultiJ1LZkU M (sys.withFixedCommit d) prm hcap sw
    (batchVariant (sys.withFixedCommit d) B N) θ B
    (JEventsZk.hidingZk M (sys.withFixedCommit d) prm θ) msgs chals

omit [DecidableEq F] [DecidableEq EF] in
/-- **The hiding state functions of a family of fixed-trace commitments are keyed by
`fixedKeyOf`.** Each member constrains only transcripts whose first message decodes under its
system, and the unsalted reading keeps the first message. -/
theorem keyedFamily_sdoomedZkFam :
    KeyedFamily (sdoomedZkFam (fslots := fslots) (slots := slots) (width := width)
      M sys prm hcap sw θ B N) (fixedKeyOf (EF := EF) sys) where
  nil := fixedKeyOf_nil sys
  vacuous _ msgs _ hk := fun _ hdec _ =>
    absurd (fixedKeyOf_of_dec0 sys B N (by rw [rawAt_unsaltMsgs] at hdec; exact hdec)) hk

/-- **Bad logs of the hiding family, charging the squeeze queries.** With the hypotheses of
`prob_not_goodLogTensorMultiSpongeJ1ZkU_le_sq` for every system `sys.withFixedCommit d` and the
events of the hiding check, a computation with at most `Nq` queries, at most `Ns` of them squeeze
queries, fails `GoodLogSponge` for the conjunction of the family with probability at most
`Ns * εmax + 3 * Nq ^ 2 / (2 |D|)`. -/
theorem prob_not_goodLogZkFam_le_sq [Fintype K] [Fintype D] [Nonempty D] (s₀ : D) (r : ℕ)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedZk M (sys.withFixedCommit d) prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk M (sys.withFixedCommit d) prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M (sys.withFixedCommit d) prm hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L (zetaBoundZkMasked sys) εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {Nq Ns : ℕ}
    (hc : c.QueryBound Nq) (hcs : c.QueryBoundOn IsSqueezeQ Ns) :
    prob (fun _ l => ¬ GoodLogSponge (doomedAll (sdoomedZkFam M sys prm hcap sw θ B N)) s₀ r l) c []
      ≤ Ns * εmax + 3 * (Nq : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  exact prob_not_goodLogSponge_le_sq h0
    (hstep_doomedAll (keyedFamily_sdoomedZkFam M sys prm hcap sw θ B N) h0
      fun d msgs _ hlen hd m => by
        have h := (fractionLE_sdoomedTensorMultiJ1LZk (M := M) (sys := sys.withFixedCommit d)
          (prm := prm) (hcap := hcap) (V := batchVariant (sys.withFixedCommit d) B N) (θ := θ)
          (B := B) hheightOk htwo
          (JEventsZk.goodOn_hidingZk (M := M) (sys := sys.withFixedCommit d) (prm := prm) hfixed
            hθ0 hθ1 hgap hL hθρ)
          hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth (hpcs d)
          (msgs := unsaltMsgs sw msgs) (by rw [length_unsaltMsgs]; exact hlen) (m.1, unsaltCom sw m.2)
          hd).mono_right (hε (unsaltMsgs sw msgs).length)
        unfold sdoomedZkFam sdoomedTensorMultiJ1LZkU
        simpa only [unsaltMsgs_append] using h)
    hc hcs

end Family

/-! ## The verifier and the experiment -/

section Defs

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (T : FixedTrace F) (σ : ℕ → ℕ → Vector K sw)

/-- **The hiding batch verifier for a key generated from the fixed traces `T`**, against an
incremental sponge oracle `f`, with the salts `σ` of the fixed-trace tree: an attempt `(d, a)` is
accepted when `d` is the root of the salted tree of `T` under the hasher of the oracle, and the
hiding batch verifier for `sys.withFixedCommit d` accepts the batch `a`. -/
noncomputable def tensorFixedAcceptsZk (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (a : D × BAttemptPrunedZk F EF D S) : Bool :=
  (Merkle.root (funHasher spongeIface f) (fixedTreeZk M sys T σ) == a.1) &&
    batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M (sys.withFixedCommit a.1) prm ι f a.2

/-- **The experiment of the hiding batch verifier for a key generated from `T`**: the adversary,
whose attempt names a digest `d` and a batch; the computation of the root of the salted tree of
the fixed traces by oracle queries; the verification of the shards of the batch within the bounds,
for `sys.withFixedCommit d`. -/
noncomputable def batchExperimentFixedZk (B : Bounds) {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → D × BAttemptPrunedZk F EF D S) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (merkleRootComp spongeIface (fixedTreeZk M sys T σ)).bind fun _ =>
      (shardsCompTensorMultiPrunedSpongeZk s₀ M (sys.withFixedCommit (attempt a).1) prm ι hcap B
        (batchFirstMessage (sys.withFixedCommit (attempt a).1) (attempt a).2.preamble)
        ((attempt a).2.proofs.toList.take B.shards) 0).bind fun b => .pure (a, b)

/-- The number of queries of the computation of the root of the salted tree of the fixed traces:
that of a tree of the depth of the real matrices. -/
noncomputable def fixedRootQueriesZk : ℕ :=
  nodeFromQueries (maxLogHeight (dimsOf (fixedMatsZk M sys T)).toList)

end Defs

/-! ## Query bounds of the experiment -/

section Queries

universe u

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (T : FixedTrace F) (σ : ℕ → ℕ → Vector K sw) (B : Bounds)

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The computation of the root of a tree of the depth of the salted tree of the fixed traces
makes at most `fixedRootQueriesZk` queries.** -/
theorem queryBound_merkleRootComp_fixedZk {X : Type u} {Y : X → Type} {A D' : Type}
    (I : HashIface X Y A D') (ms : List (Merkle.Matrix A))
    (hms : maxLogHeight (dimsOf ms).toList = maxLogHeight (dimsOf (fixedMatsZk M sys T)).toList) :
    (merkleRootComp I ms).QueryBound (fixedRootQueriesZk M sys T) := by
  have h := queryBound_merkleRootComp I ms
  rwa [hms] at h

omit [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_shardsFixedZk {A : Type}
    (attempt : A → D × BAttemptPrunedZk F EF D S) (a : A) :
    (shardsCompTensorMultiPrunedSpongeZk (fslots := fslots) (slots := slots) (width := width)
      s₀ M (sys.withFixedCommit (attempt a).1) prm ι hcap B
      (batchFirstMessage (sys.withFixedCommit (attempt a).1) (attempt a).2.preamble)
      ((attempt a).2.proofs.toList.take B.shards) 0).QueryBound
        (B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  (queryBound_shardsCompTensorMultiPrunedSpongeZk_sq s₀ M (sys.withFixedCommit (attempt a).1) prm
    ι hcap B _ _ 0).mono (Nat.mul_le_mul_right _ (List.length_take_le _ _))

omit [DecidableEq F] [DecidableEq EF] in
/-- **The queries of the experiment**: those of the adversary, those of the root computation and
at most `B.shards * shardQueriesPrunedSponge` for the verifier. -/
theorem queryBound_batchExperimentFixedZk {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → D × BAttemptPrunedZk F EF D S) :
    (batchExperimentFixedZk s₀ M sys prm ι hcap T σ B adv attempt).QueryBound
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
        fixedRootQueriesZk M sys T) := by
  refine (hadv.bind fun a => (queryBound_merkleRootComp_fixedZk M sys T spongeIface
    (fixedTreeZk M sys T σ) (maxLogHeight_fixedTreeZk M sys T σ)).bind
    fun _ => (queryBound_shardsFixedZk s₀ M sys prm ι hcap B attempt a).bind fun _ =>
      queryBound_pure _ 0).mono ?_
  omega

omit [DecidableEq F] [DecidableEq EF] in
/-- **The squeeze queries of the experiment**: those of the adversary, and at most
`B.shards * shardQueriesPrunedSponge` for the verifier; the root computation makes none. -/
theorem queryBoundOn_batchExperimentFixedZk {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Qs : ℕ}
    (hadv : adv.QueryBoundOn IsSqueezeQ Qs) (attempt : A → D × BAttemptPrunedZk F EF D S) :
    (batchExperimentFixedZk s₀ M sys prm ι hcap T σ B adv attempt).QueryBoundOn IsSqueezeQ
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  have hroot : (merkleRootComp (spongeIface (Msg := SpongeStarkMsg F EF D)
      (Chal := UTensorChal K fslots slots width)) (fixedTreeZk M sys T σ)).QueryBoundOn
        IsSqueezeQ 0 :=
    queryBoundOn_nodeFromComp _ (fun _ h => h) (fun _ _ h => h) _ _ 0 0
  exact (hadv.bind fun a => hroot.bind fun _ =>
    (queryBound_shardsFixedZk s₀ M sys prm ι hcap B attempt a).queryBoundOn.bind fun _ =>
      queryBoundOn_pure _ 0).mono (by omega)

end Queries

/-! ## Soundness -/

section Sound

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (T : FixedTrace F) (σ : ℕ → ℕ → Vector K sw) (θ : ℝ) (B : Bounds)

/-- **Soundness of the one-shard hiding batch verifier for a key generated from fixed traces,
charging the squeeze queries.** Let the key be generated from the fixed traces `T`, which pass the
shape check `fixedTraceOkZk`, with the salts `σ`, under the hypotheses of
`soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_sq` for every system
`sys.withFixedCommit d` (one shard: `B.shards = 1`). For an adversary with at most `Q` queries, at
most `Qs` of them squeeze queries, the probability that the verifier accepts an attempt `(d, a)`
(`tensorFixedAcceptsZk`), `a` within the bounds `B`, whose preamble does not satisfy
`OneShardStatementHoldsFieldFixedZk` for `T`, is at most
`(Qs + B.shards * shardQ) * εmax + 3 * (Q + B.shards * shardQ + fixedRootQueriesZk) ^ 2 / (2 |D|)`,
`shardQ = shardQueriesPrunedSponge`. -/
theorem soundness_fixedZk_sq [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedZk M (sys.withFixedCommit d) prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk M (sys.withFixedCommit d) prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M (sys.withFixedCommit d) prm hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L (zetaBoundZkMasked sys) εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOkZk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          tensorFixedAcceptsZk s₀ M sys prm ι T σ f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1).2 ∧
          ¬ OneShardStatementHoldsFieldFixedZk M sys T (attempt out.1).2.preamble)
      (batchExperimentFixedZk s₀ M sys prm ι hcap T σ B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          fixedRootQueriesZk M sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedZkFam (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys prm hcap sw θ B N
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogZkFam_le_sq M sys prm hcap sw θ B N s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hfixed hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentFixedZk s₀ M sys prm ι hcap T σ B hadv attempt)
      (queryBoundOn_batchExperimentFixedZk s₀ M sys prm ι hcap T σ B hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [tensorFixedAcceptsZk, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  -- The salted tree of the fixed traces is known to the log, with root `d`.
  have hknown₁ : TreeKnown l₁ r (fixedTreeZk M sys T σ) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedTreeZk M sys T σ) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := hrf.symm.trans hrootEq
  have hknown : TreeKnown l d (fixedTreeZk M sys' T σ) := hrd ▸ hknown₁.mono hcomp.prefix
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  -- The deterministic theorem of the member `d`.
  have hgood' : GoodLogSponge (sdoomedZkFam M sys prm hcap sw θ B N d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  have hE := JEventsZk.goodOn_hidingZk (M := M) (sys := sys') (prm := prm) hfixed hθ0 hθ1 hgap hL
    hθρ
  have hR := residualOn_hidingZk (M := M) (sys := sys') (prm := prm) hplain h2
    (by show sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F); omega) θ
  have hN' : BoundsLE sys' B N :=
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
  have hnv := verifyBatchTensorMultiArityPrunedSpongeJ1Zk_good s₀ M sys' prm ι hcap θ B
    hheightOk hshards1 hN' hcast hE hR hgood' hf (unpruneZk s₀ M sys' prm ι hcap f) pa hcomp hacc
    hcov
  -- The batch has one header and one proof.
  obtain ⟨hsz, hall⟩ :=
    shardOkTensorMultiArityZk_of_batchAcceptsZk M sys' prm ι (f := spongeToFS s₀ f) hacc
  have hne : pa.preamble.headers.size ≠ 0 := by
    have h := hacc
    simp only [batchTensorMultiArityPrunedSpongeAcceptsZk, batchTensorMultiArityPrunedAcceptsZk,
      Stark.verifyBatchTensorMultiArityZk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.1.1
  have hsz1 : pa.preamble.headers.size = 1 := by
    have := hcov.shards
    omega
  have hsz' : pa.preamble.headers.size = pa.proofs.size := hsz
  obtain ⟨hdr, hhdr⟩ : ∃ hdr, pa.preamble.headers[0]? = some hdr :=
    ⟨_, Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨proof, hproof⟩ : ∃ proof, pa.proofs[0]? = some proof :=
    ⟨_, Array.getElem?_eq_getElem (show 0 < pa.proofs.size by omega)⟩
  have hhdr1 : pa.preamble.headers = #[hdr] := array_eq_singleton_of_size_one_zk hsz1 hhdr
  obtain ⟨hshape, hactive, -, hlogs, -⟩ := hall 0 hdr proof hhdr hproof
  have hss : SingleShardSoundJZk M sys' prm θ (tupleOkZk M sys' prm θ)
      (M.baseRows (unsaltCom sw (spongeCommittedRow l))) pa.preamble hdr proof
      (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).1
      (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).2 := by
    by_contra hns
    exact hnv ⟨hdr, proof, hhdr, hproof, trivial, hns⟩
  obtain ⟨V, hball, hok, hbal⟩ := hss
  -- The fixed coordinates of the tuple are the interpolants of `T`.
  have hmem : hdr ∈ pa.preamble.headers := Array.mem_of_getElem? hhdr
  have hok' : HeaderOk sys' B hdr :=
    headerOk_of_shapeOkZk sys' prm B hshape hactive hlogs (hcov.claims hdr hmem).1
      (hcov.claims hdr hmem).2
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (hidingShape sys' M.extData.d prm hdr.active hdr.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_hidingShape_le_of_headerOk (sys := sys') hheightOk hok' M.extData.d prm).trans
      htwo
  have hheights := heights_of_shapeOkZk hshape hactive hlogs
  refine hnot ⟨hdr, hhdr1, V,
    (viewOfProofZk M hdr proof (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).1
      (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).2).β,
    (viewOfProofZk M hdr proof (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).1
      (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).2).γ,
    M.ext.toModel (viewOfProofZk M hdr proof (batchLookupZk M sys' (spongeToFS s₀ f)
      pa.preamble).1 (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).2).acc0,
    (viewOfProofZk M hdr proof (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).1
      (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).2).accs.map M.ext.toModel,
    hball.1, fun i hfix j hj => inShardBallZk_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      hheights htwoH hθ hball i hfix j hj,
    fun i r hr z hz => zeros_of_tupleOkZk hok i hr hz, hbal⟩

end Sound

end Cryptix.CertiFRI.Exec.Stark
