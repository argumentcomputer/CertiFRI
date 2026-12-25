import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorJohnsonOpen
import CryptixProofs.CertiFRI.Exec.Stark.OneShardFamily
import CryptixProofs.CertiFRI.Exec.Stark.OneShardFixedBall
import CryptixProofs.CertiFRI.Exec.Stark.OneShardStatement
import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinned

/-!
# Straight-line extraction for the one-shard verifier with a generated key (binary folding)

`soundness_tensorFixed_sq` (`Exec/Stark/OneShardFixed.lean`) bounds the probability that the
unpinned one-shard tensor verifier accepts a batch whose statement does not hold
(`OneShardStatementHolds`). This file names a witness: a function of the final log of the
experiment and of the attempt, with the same kind of bound on the probability that the verifier
accepts while that function's output is not a witness.

## The selection rule

In the Johnson regime the committed words of the shard are close to a list of at most `L` tuples
(`InShardBall`). There are no pinned values. The proof opens every committed column at the
out-of-domain point `ζ` (and at its successor on the trace domain); these openings play the role
of the pins: the extractor selects a member of the shard ball, quotients included, that takes
the opened values (`OpensTo`). The state function `sdoomedTensorJ1O` charges the constraint
rounds member by member, so in a good log every member that opens to the proof satisfies the
constraints (otherwise its identity at `ζ` would fail, which the verifier checks on the opened
values) and has balanced lookups; one such member exists because the opening protocol accepted;
and distinct members of the stage-1 ball differ at `ζ` (`ZetaSeparates01`), which adds
`L² · 2 ^ maxLogDegree / |K|` to the error of the `ζ` round.

## The extractor

`extractOneShard s₀ M sys T θ l a` reads the log `l` and the attempt `a = (d, batch)`:

1. **`ζ`** (`extractZetaOneShard`): the out-of-domain point of the run of the verifier on `a`
   against an oracle that agrees with `l` and accepts `a`, if there is one;
2. **words**: the committed rows of `l` (`spongeCommittedRow l`) under the commitments of the key,
   the header and the proof;
3. **selection** (`openSelect`): a member of the shard ball with quotients at agreement `θ` that
   opens to the values of the proof at `ζ`; its `pre`, `main` and `stage2` coordinates, read as a
   family over the pairs of the preamble (`oneShardTuple`).

It does not rewind and reads no answer outside `l`.

## Main results

* `OneShardFieldWitness`: the statement for a given family, with lookup balance in the field.
* `statementWitness_of_fieldWitness`: with the checks `oneShardBalanceKeyOk` and `statementOk`,
  a field witness is a witness of the statement of one shard (`StatementWitness` for
  `oneShardBounds`, the body of `OneShardStatementHolds`).
* `knowledge_tensorFixed_field_unique_sq`: the probability that the verifier accepts while the
  extracted family is not a field witness, or its stage-1 projection is not the only member of
  the stage-1 ball with its values at `ζ`, is at most
  `(Qs + shardQ) · εmax + 3 (Q + shardQ + fixedRootQueries) ^ 2 / (2 |D|)`, `εmax` bounding the
  round errors `roundErrJ1O`.
* `knowledge_tensorFixed_unique_sq`, `knowledge_tensorFixed_sq`: the same for the statement of
  one shard, under the checks of integer balance.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## The keyed family -/

section Family

variable (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds) (N : ℕ)

/-- **The refined single-shard state functions of the systems `sys.withFixedCommit d`.** -/
def sdoomedTensorJ1OFam (d : D) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedTensorJ1O M (sys.withFixedCommit d) (batchVariant (sys.withFixedCommit d) B N) θ B
    msgs chals

omit [DecidableEq F] [DecidableEq EF] in
/-- The refined state functions of a family of fixed-trace commitments are keyed by
`fixedKeyOf`. -/
theorem keyedFamily_sdoomedTensorJ1O :
    KeyedFamily (sdoomedTensorJ1OFam (fslots := fslots) (slots := slots) (width := width)
      M sys θ B N) (fixedKeyOf (EF := EF) sys) where
  nil := fixedKeyOf_nil sys
  vacuous _ _ _ hk := fun _ hdec _ => absurd (fixedKeyOf_of_dec0 sys B N hdec) hk

/-- **Bad logs of the refined family, charging the squeeze queries.** -/
theorem prob_not_goodLogTensorJ1OFam_le_sq [Fintype K] [Fintype D] [Nonempty D] (s₀ : D) (r : ℕ)
    (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M (sys.withFixedCommit d)))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M (sys.withFixedCommit d) hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {Nq Ns : ℕ}
    (hc : c.QueryBound Nq) (hcs : c.QueryBoundOn IsSqueezeQ Ns) :
    prob (fun _ l => ¬ GoodLogSponge (doomedAll (sdoomedTensorJ1OFam M sys θ B N)) s₀ r l) c [] ≤
      Ns * εmax + 3 * (Nq : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le_sq h0
    (hstep_doomedAll (keyedFamily_sdoomedTensorJ1O M sys θ B N) h0
      fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorJ1O (sys := sys.withFixedCommit d) hheightOk htwo hεpcs hθ0 hθ1
          hgap hL hfslots hslots hcommit hquery hwidth (hpcs d) hlen m hd).mono_right
          (hε msgs.length))
    hc hcs

end Family

/-! ## The witness for a given family -/

section Witness

variable (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- **The family `w` witnesses the statement of a batch with balance in the field**: the
conditions of `StatementWitness` on degrees, fixed columns and constraints, and lookup messages
balanced in the field. -/
def OneShardFieldWitness (pre : BatchPreamble F D)
    (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]) : Prop :=
  (∀ q ∈ shardPairs pre, ∀ i,
      (w q.1 q.2.2 i).natDegree ≤ 2 ^ q.2.1.logDegrees.getD q.2.2.2 0) ∧
    (∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
      ∀ i : Fin (w12 (sys.circuits.getD q.2.2.1 default)),
        (i : ℕ) < (sys.circuits.getD q.2.2.1 default).preprocessedWidth →
          w q.1 q.2.2 i = fixedInterp M T q.2.2.1 i) ∧
    (∃ (β γ : K) (acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K)
        (accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K),
      ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ (acc0 q) (accs q) q.2.2
        (colsOfTuple (sys.circuits.getD q.2.2.1 default)
          (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
    Balanced (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p))

variable {M sys T}

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **A field witness of a preamble of one shard is a witness of its statement**, under the key
check of integer balance for one shard and the check of the claims and messages. -/
theorem statementWitness_of_fieldWitness {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D} {hdr : ShardHeader F D} (hpre : PreOk sys B.toBounds pre)
    (hhdr : pre.headers = #[hdr])
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hw : OneShardFieldWitness M sys T pre w)
    (hkey : oneShardBalanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    StatementWitness M sys T (oneShardBounds sys B) pre w := by
  obtain ⟨hdeg, hfix, ⟨β, γ, acc0, accs, hfail⟩, hbal⟩ := hw
  obtain ⟨S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩ :=
    intBalanced_batchItemsJ_of_checks (B := oneShardBounds sys B) (w := w)
      (preOk_oneShardBounds hpre hhdr) (rowBudgetOk_oneShardBounds hpre hhdr) hfail hbal hkey hstmt
  exact ⟨hdeg, hfix, ⟨β, γ, acc0, accs, hfail⟩, S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **A shard-wide tuple of the ball gives a field witness of the preamble of one shard**: its
family over the pairs (`oneShardTuple`) has the degrees of the ball, the given fixed columns, no
constraint failure and the lookup messages of the tuple. -/
theorem oneShardFieldWitness_of_tuple {pre : BatchPreamble F D} {hdr : ShardHeader F D}
    (hhdr : pre.headers = #[hdr]) {V : ShardTuple sys hdr.active w12 K}
    (hdeg : ∀ i j, (V i j).degree < (2 ^ hdr.logDegrees.getD i.val 0 + 1 : ℕ))
    (hfixedV : ∀ i : Fin (activeIndices hdr.active).length,
      (sys.preprocessedIndices.getD (activeIndices hdr.active)[i] none).isSome →
      ∀ j : Fin (w12 (sys.circuits.getD (activeIndices hdr.active)[i] default)),
        (j : ℕ) < (sys.circuits.getD (activeIndices hdr.active)[i] default).preprocessedWidth →
          V i j = fixedInterp M T (activeIndices hdr.active)[i] j)
    {β γ acc0 : K} {accs : Array K}
    (hok : ∀ i : Fin (activeIndices hdr.active).length,
      ¬ CircCFail M sys hdr.logDegrees β γ acc0 accs ((activeIndices hdr.active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default)
          (qwOf M (sys.circuits.getD (activeIndices hdr.active)[i] default)) (V i)))
    (hbal : Balanced (allTupleItems M sys pre hdr (projShard01 sys V))) :
    OneShardFieldWitness M sys T pre (oneShardTuple sys hdr V) := by
  refine ⟨fun q hq j => ?_, fun q hq hfix j hj => ?_,
    ⟨β, γ, fun _ => acc0, fun _ => accs, fun q hq => ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
    rw [oneShardTuple_pair]
    exact natDegree_le_iff_degree_le.mpr (Order.le_of_lt_succ (by exact_mod_cast hdeg i j))
  · obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
    rw [oneShardTuple_pair]
    exact hfixedV i hfix j hj
  · obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
    rw [oneShardTuple_pair]
    exact hok i
  · rw [batchItemsJ_oneShardTuple hhdr]
    exact hbal

end Witness

/-! ## The extractor -/

section Extractor

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)

open Classical in
/-- **The selection by the openings**: a member of the shard ball with quotients, for the
committed rows `com`, the header `hdr` and the commitments of `proof`, that opens to the values
of `proof` at `ζ`, if there is one, and `0` otherwise. -/
noncomputable def openSelect {InputProof CommitProof : Type} (com : Compiled.Committed K D)
    (hdr : ShardHeader F D) (proof : Proof F EF D InputProof CommitProof) (ζ : EF) :
    ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K :=
  if h : ∃ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit proof.stage2Commit
        proof.quotientCommit θ (fun c => w12 c + qwOf M c) W ∧
      OpensTo M sys hdr.active hdr.logDegrees proof ζ W then
    Classical.choose h
  else fun _ _ => 0

variable {M sys θ} in
omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The selection is a member of the ball that opens to the proof when there is one. -/
theorem openSelect_spec {InputProof CommitProof : Type} {com : Compiled.Committed K D}
    {hdr : ShardHeader F D} {proof : Proof F EF D InputProof CommitProof} {ζ : EF}
    (h : ∃ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit proof.stage2Commit
        proof.quotientCommit θ (fun c => w12 c + qwOf M c) W ∧
      OpensTo M sys hdr.active hdr.logDegrees proof ζ W) :
    InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit proof.stage2Commit
        proof.quotientCommit θ (fun c => w12 c + qwOf M c) (openSelect M sys θ com hdr proof ζ) ∧
      OpensTo M sys hdr.active hdr.logDegrees proof ζ (openSelect M sys θ com hdr proof ζ) := by
  unfold openSelect
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

open Classical in
/-- **The out-of-domain point read off the log**: that of the run of the verifier on the attempt
`a = (d, batch)` against an oracle that agrees with `l` and accepts `a`, if there is one. -/
noncomputable def extractZetaOneShard (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) : Option EF :=
  if h : ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ∧ tensorFixedAccepts s₀ M sys T f a = true then
    some (zetaOfBatchTensor s₀ M (sys.withFixedCommit a.1) (Classical.choose h) a.2)
  else none

/-- **The selected tuple of the shard** for the log `l` and the attempt `a`: the selection by the
openings at the point read off the log, under the committed rows of the log, for the header and
the proof of shard `0`. -/
noncomputable def extractOneShardTuple (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) (hdr : ShardHeader F D)
    (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) :
    ShardTuple (sys.withFixedCommit a.1) hdr.active (fun c => w12 c + qwOf M c) K :=
  match extractZetaOneShard s₀ M sys T l a with
  | none => fun _ _ => 0
  | some ζ => openSelect M (sys.withFixedCommit a.1) θ (M.baseRows (spongeCommittedRow l)) hdr
      proof ζ

/-- **The extractor for the one-shard verifier with a key generated from the fixed traces `T`**:
from the log `l` and the attempt `a = (d, batch)`, the `pre`, `main` and `stage2` coordinates of
the selected tuple of shard `0`, as a family over the pairs of the preamble. -/
noncomputable def extractOneShard (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X] :=
  match a.2.preamble.headers[0]?, a.2.proofs[0]? with
  | some hdr, some proof => oneShardTuple (sys.withFixedCommit a.1) hdr
      (projShard12 M (sys.withFixedCommit a.1) (extractOneShardTuple s₀ M sys T θ l a hdr proof))
  | _, _ => fun _ _ _ => 0

variable {s₀ M sys T θ}

/-- The point read off the log, when some oracle that agrees with it accepts: that of an oracle
that agrees with the log and accepts. -/
theorem extractZetaOneShard_spec {l : Log (STAnsSponge F EF D K fslots slots width)}
    {a : D × BAttemptPruned F EF D}
    (h : ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ∧ tensorFixedAccepts s₀ M sys T f a = true) :
    ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ∧ tensorFixedAccepts s₀ M sys T f a = true ∧
        extractZetaOneShard s₀ M sys T l a =
          some (zetaOfBatchTensor s₀ M (sys.withFixedCommit a.1) f a.2) := by
  refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
  unfold extractZetaOneShard
  rw [dite_eq_left_of_eq_true (eq_true h)]

/-- **The extractor depends on the log only through its committed rows and the oracles that
agree with it.** -/
theorem extractOneShard_congr {l l' : Log (STAnsSponge F EF D K fslots slots width)}
    (hrows : spongeCommittedRow l = spongeCommittedRow l')
    (hagree : ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ↔ (∀ x y, l'.dlookup x = some y → f x = y))
    (a : D × BAttemptPruned F EF D) :
    extractOneShard s₀ M sys T θ l a = extractOneShard s₀ M sys T θ l' a := by
  have hz : extractZetaOneShard s₀ M sys T l a = extractZetaOneShard s₀ M sys T l' a := by
    classical
    have hp : (fun f : ∀ x, STAnsSponge F EF D K fslots slots width x =>
        (∀ x y, l.dlookup x = some y → f x = y) ∧ tensorFixedAccepts s₀ M sys T f a = true) =
        (fun f => (∀ x y, l'.dlookup x = some y → f x = y) ∧
          tensorFixedAccepts s₀ M sys T f a = true) :=
      funext fun f => propext (and_congr_left' (hagree f))
    unfold extractZetaOneShard
    exact congrArg (fun P : (∀ x, STAnsSponge F EF D K fslots slots width x) → Prop =>
      if h : ∃ f, P f then
        some (zetaOfBatchTensor s₀ M (sys.withFixedCommit a.1) (Classical.choose h) a.2)
      else none) hp
  unfold extractOneShard extractOneShardTuple
  rw [hz, hrows]

end Extractor
/-! ## What acceptance gives without the log -/

section Accepts

variable {M : StarkModel F EF K} {sys : System F D}

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- **An accepted batch within the bounds of one shard has one header and one proof**, the
header agrees with the proof, and the preamble is within the bounds. -/
theorem oneShard_of_batchTensorPrunedAccepts {f : ∀ x, STAns F EF D K fslots slots width x}
    {B : Bounds} (hshards1 : B.shards = 1) {a : BAttemptPruned F EF D}
    (hacc : batchTensorPrunedAccepts M sys f a = true) (hcov : BatchCoveredPruned B a) :
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.preamble.headers[0]? = some hdr ∧ a.proofs[0]? = some proof ∧
      a.preamble.headers = #[hdr] ∧ PreOk sys B a.preamble ∧
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
      hdr.logDegrees = proof.logDegrees := by
  obtain ⟨hsz, hall⟩ := shardOkTensor_of_batchTensorPrunedAccepts M sys hacc
  have hne : a.preamble.headers.size ≠ 0 := by
    have h := hacc
    simp only [batchTensorPrunedAccepts, Stark.verifyBatchTensor,
      Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.1.1
  have hsz1 : a.preamble.headers.size = 1 := by
    have := hcov.shards
    omega
  have h0h : 0 < a.preamble.headers.size := by omega
  have h0p : 0 < a.proofs.size := by omega
  have hhdr : a.preamble.headers[0]? = some a.preamble.headers[0] := Array.getElem?_eq_getElem h0h
  have hproof : a.proofs[0]? = some a.proofs[0] := Array.getElem?_eq_getElem h0p
  obtain ⟨hshape, hactive, -, hlogs, -⟩ := hall 0 _ _ hhdr hproof
  refine ⟨a.preamble.headers[0], a.proofs[0], hhdr, hproof,
    array_eq_singleton_of_size_one' hsz1 hhdr, ?_, hshape, hactive, hlogs⟩
  refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
  obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
  have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
  obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
    hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
  exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
    (hcov.claims h hh).2

end Accepts

/-! ## Knowledge soundness -/

section Main

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)

/-- **The stage-1 tuple of the extraction is determined by the log and the openings**: the point
`ζ` is read off the log, the selected tuple of shard `0` is a member of the shard ball
under the committed rows of the log and opens to the values of the proof at
`ζ`, and its `pre` and `main` coordinates are the only member of the stage-1 ball of the shard,
under the committed rows of the log, with their values at `ζ`. -/
def ExtractedStageOneUnique (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) : Prop :=
  ∃ (ζ : EF) (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
    extractZetaOneShard s₀ M sys T l a = some ζ ∧ a.2.preamble.headers[0]? = some hdr ∧
    a.2.proofs[0]? = some proof ∧
    InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) hdr.active
      hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
      (fun c => w12 c + qwOf M c) (extractOneShardTuple s₀ M sys T θ l a hdr proof) ∧
    OpensTo M (sys.withFixedCommit a.1) hdr.active hdr.logDegrees proof ζ
      (extractOneShardTuple s₀ M sys T θ l a hdr proof) ∧
    ∀ U : ShardTuple (sys.withFixedCommit a.1) hdr.active w01 K,
      InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) hdr.active
        hdr.logDegrees hdr.stage1Commit default default θ w01 U →
      (∀ i j, (U i j).eval (M.ext.toModel ζ) =
        (projShard01 (sys.withFixedCommit a.1) (projShard12 M (sys.withFixedCommit a.1)
          (extractOneShardTuple s₀ M sys T θ l a hdr proof)) i j).eval (M.ext.toModel ζ)) →
      U = projShard01 (sys.withFixedCommit a.1) (projShard12 M (sys.withFixedCommit a.1)
        (extractOneShardTuple s₀ M sys T θ l a hdr proof))

/-- **The extraction is valid with balance in the field**: the extracted family is a field
witness of the preamble, and the extracted stage-1 tuple is determined by the log and the
openings. -/
def ExtractedOneShardFieldValid (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) : Prop :=
  OneShardFieldWitness M sys T a.2.preamble (extractOneShard s₀ M sys T θ l a) ∧
    ExtractedStageOneUnique s₀ M sys T θ l a

/-- **The extraction is valid**: the extracted family witnesses the statement of one shard
(`StatementWitness` for `oneShardBounds`, whose existence is `OneShardStatementHolds`), and the
extracted stage-1 tuple is determined by the log and the openings. -/
def ExtractedOneShardValid (B : BatchBounds) (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) : Prop :=
  StatementWitness M sys T (oneShardBounds sys B) a.2.preamble (extractOneShard s₀ M sys T θ l a) ∧
    ExtractedStageOneUnique s₀ M sys T θ l a

/-- **Knowledge soundness of the one-shard verifier for a key generated from fixed traces, with
balance in the field and the stage-1 tuple determined by the openings, charging the squeeze
queries.** Under the hypotheses of `soundness_tensorFixed_sq` without the checks of integer
balance, with the round errors of the refined state function `roundErrJ1O` bounded by `εmax`:
for an adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability
that the verifier accepts an attempt `(d, a)`, `a` within the bounds, while the extraction from
the final log is not valid (`ExtractedOneShardFieldValid`), is at most
`(Qs + B.shards * shardQ) * εmax + 3 * (Q + B.shards * shardQ + fixedRootQueries) ^ 2 / (2 |D|)`,
`shardQ = shardQueriesPrunedSponge`. -/
theorem knowledge_tensorFixed_field_unique_sq [Fintype K] [Fintype D] [Nonempty D]
    (B : Bounds) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M (sys.withFixedCommit d)))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M (sys.withFixedCommit d) hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedAccepts s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B (attempt out.1).2 ∧
          ¬ ExtractedOneShardFieldValid s₀ M sys T θ l (attempt out.1))
      (batchExperimentTensorFixed s₀ M sys T B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedTensorJ1O (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys θ B N
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorJ1OFam_le_sq M sys θ B N s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorFixed s₀ M sys T B hadv attempt)
      (queryBoundOn_batchExperimentTensorFixed s₀ M sys T B hadvS attempt))
  rintro out l hout ⟨hex, hcov, hnot⟩ hgood
  obtain ⟨f, hf, hacc0, hz⟩ := extractZetaOneShard_spec hex
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  have hacc := hacc0
  simp only [tensorFixedAccepts, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  -- The tree of the fixed traces is known to the log, with root `d`.
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hgood' : GoodLogSponge (sdoomedTensorJ1OFam M sys θ B N d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  -- The shard of the batch.
  obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', hshape, hactive, hlogs⟩ :=
    oneShard_of_batchTensorPrunedAccepts (M := M) (sys := sys') hshards1 hacc hcov
  have hok' : HeaderOk sys' B hdr := hpre'.header hdr (by rw [hhdr1]; simp)
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (starkShape sys' M.extData.d hdr.active hdr.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys') hheightOk hok').trans htwo
  obtain ⟨hex1, hok, hsep⟩ := verifyBatchTensorPrunedSpongeJ1O_good s₀ M sys' θ B hplain h2
    hfixed hheightOk ((Nat.le_add_right _ _).trans htwo) hshards1
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hlb hθρ hgood' hf
    pa hcomp hacc hcov hdr proof hh hp
  set ζ := zetaOfBatchTensor s₀ M sys' f pa
  set W := extractOneShardTuple s₀ M sys T θ l (attempt a) hdr proof with hWdef
  have hW : W = openSelect M sys' θ (M.baseRows (spongeCommittedRow l)) hdr proof ζ := by
    rw [hWdef]; unfold extractOneShardTuple; rw [hz]
  obtain ⟨hWball, hWopen⟩ := openSelect_spec hex1
  rw [← hW] at hWball hWopen
  obtain ⟨hcons, hbal⟩ := hok W hWball hWopen
  have hext : extractOneShard s₀ M sys T θ l (attempt a) =
      oneShardTuple sys' hdr (projShard12 M sys' W) := by
    rw [hWdef]; unfold extractOneShard; rw [hh, hp]
  have hU0 : InShardBall M sys' (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
      hdr.stage1Commit default default θ w01 (projShard01 sys' (projShard12 M sys' W)) :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp
      (inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega)
        (inShardBall_projShardLE (fun c => Nat.le_add_right (w12 c) (qwOf M c)) hWball))
  refine hnot ⟨?_, ζ, hdr, proof, hz, hh, hp, hWball, hWopen,
    fun U hU hev => hsep U _ hU hU0 hev⟩
  rw [hext]
  refine oneShardFieldWitness_of_tuple (sys := sys') hhdr1 (fun i j => hWball.1 i _)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_shapeOk hshape hactive hlogs) htwoH hθ hWball i hfix _ hj) hcons hbal

/-- **Knowledge soundness of the one-shard verifier for a key generated from fixed traces, with
the stage-1 tuple determined by the openings, charging the squeeze queries.** Under the
hypotheses of `knowledge_tensorFixed_field_unique_sq` and the checks of integer balance for one
shard (`oneShardBalanceKeyOk`) in characteristic `char`, the probability that the verifier
accepts an attempt `(d, a)`, `a` within the bounds with claims and messages that pass
`statementOk`, while the extraction is not valid (`ExtractedOneShardValid`: the extracted family
witnesses `OneShardStatementHolds`), is at most the same bound. -/
theorem knowledge_tensorFixed_unique_sq [Fintype K] [Fintype D] [Nonempty D] {char : ℕ}
    [CharP K char] (B : BatchBounds) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M (sys.withFixedCommit d)))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M (sys.withFixedCommit d) hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hkey : oneShardBalanceKeyOk char B sys = true) (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedAccepts s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.preamble)
            (attempt out.1).2.preamble.messages = true ∧
          ¬ ExtractedOneShardValid s₀ M sys T θ B l (attempt out.1))
      (batchExperimentTensorFixed s₀ M sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono (fun out l ⟨hex, hcov, hstmt, hnot⟩ => ⟨hex, hcov, fun hv => hnot ⟨?_, hv.2⟩⟩)
    _ _).trans
    (knowledge_tensorFixed_field_unique_sq s₀ M sys T θ B.toBounds hplain h2 hfixed hheightOk htwo
      hshards1 hN hcast hlb hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
      hT hadv hadvS attempt)
  obtain ⟨f, -, hacc⟩ := hex
  simp only [tensorFixedAccepts, Bool.and_eq_true] at hacc
  obtain ⟨hdr, -, -, -, hhdr1, hpre', -⟩ :=
    oneShard_of_batchTensorPrunedAccepts (M := M) (sys := sys.withFixedCommit (attempt out.1).1)
      hshards1 hacc.2 hcov
  have hpre : PreOk sys B.toBounds (attempt out.1).2.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  exact statementWitness_of_fieldWitness hpre hhdr1 hv.1 hkey hstmt

/-- **Knowledge soundness of the one-shard verifier for a key generated from fixed traces.** The
probability that the verifier accepts while the extracted family does not witness the statement
of one shard is at most the bound of `knowledge_tensorFixed_unique_sq`. -/
theorem knowledge_tensorFixed_sq [Fintype K] [Fintype D] [Nonempty D] {char : ℕ}
    [CharP K char] (B : BatchBounds) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M (sys.withFixedCommit d)))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M (sys.withFixedCommit d) hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hkey : oneShardBalanceKeyOk char B sys = true) (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedAccepts s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.preamble)
            (attempt out.1).2.preamble.messages = true ∧
          ¬ StatementWitness M sys T (oneShardBounds sys B) (attempt out.1).2.preamble
            (extractOneShard s₀ M sys T θ l (attempt out.1)))
      (batchExperimentTensorFixed s₀ M sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  (prob_mono (fun _ _ ⟨hacc, hcov, hstmt, hnot⟩ => ⟨hacc, hcov, hstmt, fun h => hnot h.1⟩) _ _).trans
    (knowledge_tensorFixed_unique_sq s₀ M sys T θ B hplain h2 hfixed hheightOk htwo hshards1 hN
      hcast hlb hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0 hkey hT hadv
      hadvS attempt)

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- A witness of the statement of one shard makes it hold: the event of `soundness_tensorFixed_sq`
is contained in that of `knowledge_tensorFixed_sq`, for every extractor. -/
theorem oneShardStatementHolds_of_statementWitness {B : BatchBounds} {pre : BatchPreamble F D}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : StatementWitness M sys T (oneShardBounds sys B) pre w) :
    OneShardStatementHolds M sys T B pre :=
  ⟨w, h⟩

end Main

end Cryptix.CertiFRI.Exec.Stark
