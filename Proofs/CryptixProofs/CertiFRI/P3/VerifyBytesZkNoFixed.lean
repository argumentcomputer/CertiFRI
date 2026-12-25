import CryptixProofs.CertiFRI.P3.VerifyBytesZkSq
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardResidualZk
import CryptixProofs.CertiFRI.Exec.Stark.StatementPlain

/-!
# One-shard byte-level soundness of the hiding verifier, with the statement of the shard

`VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_sq` (`P3/VerifyBytesZkSq.lean`)
concludes, for an accepted one-shard hiding batch, that for every ideal log and oracle the shard
has a tuple of its hiding ball satisfying the constraints of the hiding check with balanced
lookup messages. This file reads that conclusion as a statement about the preamble alone, with
lookup balance in the field and no check of the key's channels, the hiding counterparts of
`OneShardStatementHoldsField` and `OneShardStatementHoldsFieldPlain` (`verified128/unpinned`,
`Exec/Stark/OneShardField.lean`).

A hiding proof commits to every column at twice the height of its trace, so the tuple of a shard
has degree at most `2 ^ (k + 1)` for a trace of `2 ^ k` rows, and its rows are its values on the
trace domain of order `2 ^ k`. The constraints of the hiding check are those of the system on
these rows (`circCFail_hidingView_iff`); with more than one active circuit the lookup boundary
terms carry masks, which only the lookup constraints read: every zero of a graph is a constraint
value of both checks (`getD_constraintVals_zero`, `getD_constraintValsSel_zero`), and the masks
cancel in the lookup sum of the shard (`lookupSum_of_forall_not_circCFailMasked`), which is
already the balance of the tuple.

A key without fixed traces commits to nothing, so the theorem for the key handed to the adversary
says all there is to say; for a key with fixed traces the fixed coordinates of the tuple are not
tied to the fixed traces by these statements.

## Main definitions

* `OneShardStatementHoldsFieldZk`: the preamble has one header, and there is one tuple per active
  circuit, of degree at most `2 ^ (k + 1)`, on whose rows every zero of every graph vanishes at
  some lookup challenges and accumulators, whose lookup messages with the claims and the messages
  of the batch are balanced in the field.
* `OneShardStatementHoldsFieldPlainZk`: the same with every zero vanishing on every row of the
  fixed and main columns alone, without lookup trace, public values or challenges.

## Main results

* `zeros_of_tupleOkZk`: the constraints of the hiding check, masked or not, give the zeros.
* `oneShardStatementHoldsFieldZk_of_not_violates`: a one-shard hiding batch that does not
  violate `BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk` for some log and oracle satisfies
  `OneShardStatementHoldsFieldZk`.
* `OneShardStatementHoldsFieldZk.plain`: for plain zeros (`Admissible.constraintsPlainOk`).
* `verifyBytesZk_oneShard_soundness_v6zk_field_sq`,
  `verifyBytesZk_oneShard_soundness_v6zk_plain_field_sq`: the byte-level theorems with these
  statements, bound `(5 (Q + N) + SQ) · (3/4) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 +
  hybridLoss c N Q`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

/-! ## The statements -/

/-- **The statement of a one-shard hiding batch with lookup balance in the field.** The preamble
has a single header `hdr`; there is one tuple of polynomials per active circuit, with one
coordinate per fixed, main and stage-2 column of the circuit, of degree at most `2 ^ (k + 1)` for
a trace of `2 ^ k` rows, such that at some lookup challenges and accumulators every zero of the
graph of every active circuit vanishes on every row of its trace, and the lookup messages of the
fixed and main coordinates, with the claims of the shard and the messages of the batch, are
balanced in the field. -/
def OneShardStatementHoldsFieldZk {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F]
    [DecidableEq EF] (M : StarkModel F EF K) (sys : System F D) (pre : BatchPreamble F D) :
    Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ (V : ShardTuple sys hdr.active w12 K) (β γ acc0 : K) (accs : Array K),
      (∀ i j, (V i j).degree < (2 ^ (hdr.logDegrees.getD i.val 0 + 1) + 1 : ℕ)) ∧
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

/-- **The plain statement of a one-shard hiding batch with lookup balance in the field**:
`OneShardStatementHoldsFieldZk` with every zero vanishing on every row of the fixed and main
coordinates alone, evaluated without lookup trace, public values or challenges. -/
def OneShardStatementHoldsFieldPlainZk {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
    [DecidableEq F] [DecidableEq EF] (M : StarkModel F EF K) (sys : System F D)
    (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ V : ShardTuple sys hdr.active w12 K,
      (∀ i j, (V i j).degree < (2 ^ (hdr.logDegrees.getD i.val 0 + 1) + 1 : ℕ)) ∧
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

/-! ## The circuits of the hiding check -/

/-- The circuits of the hiding check have the graphs of the system. -/
theorem getD_hidingView_graph {F D : Type} (sys : System F D) (ci : ℕ) :
    (sys.hidingView.circuits.getD ci default).graph = (sys.circuits.getD ci default).graph := by
  rcases lt_or_ge ci sys.circuits.size with hlt | hge
  · have h : sys.hidingView.circuits.getD ci default =
        (sys.circuits.getD ci default).hidingView := by
      simp [System.hidingView, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [h]
    rfl
  · have h : sys.hidingView.circuits.getD ci default = default := by
      simp [System.hidingView, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_none (show sys.circuits.size ≤ ci from hge)]
    have h' : sys.circuits.getD ci default = default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge]
    rw [h, h']

/-- The circuits of the hiding check have the rows of the system. -/
theorem pointRow_getD_hidingView {F D K : Type} [Field K] (sys : System F D) (ci n : ℕ) (g : K)
    (cols : Columns K) (publics : Array K) (x : K) :
    pointRow (sys.hidingView.circuits.getD ci default) n g cols publics x =
      pointRow (sys.circuits.getD ci default) n g cols publics x := by
  rcases lt_or_ge ci sys.circuits.size with hlt | hge
  · have h : sys.hidingView.circuits.getD ci default =
        (sys.circuits.getD ci default).hidingView := by
      simp [System.hidingView, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [h]
    rfl
  · have h : sys.hidingView.circuits.getD ci default = default := by
      simp [System.hidingView, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_none (show sys.circuits.size ≤ ci from hge)]
    have h' : sys.circuits.getD ci default = default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge]
    rw [h, h']

/-- The rows of the columns of a tuple read by the circuit of the hiding check are those read by
the circuit: they differ only in the quotient, which a row does not read. -/
theorem pointRow_colsOfTuple_hidingView {F K : Type} [Field K] (c : Circuit F) (q q' : ℕ)
    {m : ℕ} (u : Fin m → K[X]) (n : ℕ) (g : K) (publics : Array K) (x : K) :
    pointRow c n g (colsOfTuple c.hidingView q u) publics x =
      pointRow c n g (colsOfTuple c q' u) publics x := by
  unfold pointRow
  rfl

/-! ## The zeros of a tuple satisfying the hiding check -/

/-- **The constraints of the hiding check give the zeros of the graphs.** A shard tuple satisfying
the constraints of the hiding check (`tupleOkZk`: the masked check with more than one active
circuit, the check of `System.hidingView` otherwise) has every zero of the graph of every active
circuit vanish on every row of its trace, at the challenges and accumulators of the view. -/
theorem zeros_of_tupleOkZk {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F]
    [DecidableEq EF] {M : StarkModel F EF K} {sys : System F D} {prm : HidingParams} {θ : ℝ}
    {v : ShardView F EF D K} {com : Compiled.Committed K D}
    {V : ShardTuple sys v.hdr.active w12 K} (h : tupleOkZk M sys prm θ v com V)
    (i : Fin (activeIndices v.hdr.active).length) {r : ℕ}
    (hr : r < 2 ^ v.hdr.logDegrees.getD i.val 0) {z : ℕ}
    (hz : z ∈ (sys.circuits.getD (activeIndices v.hdr.active)[i] default).graph.zeros) :
    (sweep M.base.toModel (sys.circuits.getD (activeIndices v.hdr.active)[i] default).graph.nodes
      (pointRow (sys.circuits.getD (activeIndices v.hdr.active)[i] default)
        (2 ^ v.hdr.logDegrees.getD i.val 0) (M.gen (v.hdr.logDegrees.getD i.val 0))
        (colsOfTuple (sys.circuits.getD (activeIndices v.hdr.active)[i] default) 0 (V i))
        (shardPublics M v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) i.val)
        (M.gen (v.hdr.logDegrees.getD i.val 0) ^ r))).getD z 0 = 0 := by
  obtain ⟨n, hn, rfl⟩ := Array.mem_iff_getElem.mp hz
  unfold tupleOkZk tupleOkIte at h
  split_ifs at h with hu
  · obtain ⟨u, -, hno⟩ := h
    have hn' : n < (sys.hidingView.circuits.getD (activeIndices v.hdr.active)[i]
        default).graph.zeros.size := by
      rw [getD_hidingView_graph]
      exact hn
    have hval : (circRowValsMasked M sys.hidingView v.hdr.logDegrees v.β v.γ
        (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) (activeIndices v.hdr.active).length
        (tupleAt u) ((activeIndices v.hdr.active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices v.hdr.active)[i] default).hidingView
          (qwOf M (sys.circuits.getD (activeIndices v.hdr.active)[i] default).hidingView) (V i))
        (M.gen (v.hdr.logDegrees.getD i.val 0) ^ r)).getD n 0 = 0 := by
      by_contra hne
      exact hno i ⟨r, hr, n, hne⟩
    rw [circRowValsMasked, rowValsMasked, getD_constraintValsSel_zero _ _ _ _ _ _ _ hn',
      getD_hidingView_graph, pointRow_getD_hidingView,
      Array.getD_eq_getD_getElem?
        (xs := (sys.circuits.getD (activeIndices v.hdr.active)[i] default).graph.zeros),
      Array.getElem?_eq_getElem hn, Option.getD_some] at hval
    rw [← pointRow_colsOfTuple_hidingView _ (qwOf M
      (sys.circuits.getD (activeIndices v.hdr.active)[i] default).hidingView) 0]
    exact hval
  · have hval : (circRowVals M sys v.hdr.logDegrees v.β v.γ (M.ext.toModel v.acc0)
        (v.accs.map M.ext.toModel) ((activeIndices v.hdr.active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices v.hdr.active)[i] default).hidingView
          (qwOf M (sys.circuits.getD (activeIndices v.hdr.active)[i] default).hidingView) (V i))
        (M.gen (v.hdr.logDegrees.getD i.val 0) ^ r)).getD n 0 = 0 := by
      by_contra hne
      exact h i (circCFail_hidingView_iff.mpr ⟨r, hr, n, hne⟩)
    rw [circRowVals, getD_constraintVals_zero _ _ _ _ _ _ hn,
      Array.getD_eq_getD_getElem?
        (xs := (sys.circuits.getD (activeIndices v.hdr.active)[i] default).graph.zeros),
      Array.getElem?_eq_getElem hn, Option.getD_some] at hval
    rw [← pointRow_colsOfTuple_hidingView _ (qwOf M
      (sys.circuits.getD (activeIndices v.hdr.active)[i] default).hidingView) 0]
    exact hval

/-! ## The statement from the ideal conclusion -/

/-- An array of size one with first entry `x` is `#[x]`. -/
theorem array_eq_singleton_of_size_one_zk {α : Type} {arr : Array α} {x : α}
    (hsz : arr.size = 1) (h0 : arr[0]? = some x) : arr = #[x] := by
  cases arr with
  | mk l =>
    cases l with
    | nil => cases hsz
    | cons a t =>
      cases t with
      | nil =>
        have hax : a = x := Option.some.inj h0
        subst hax; rfl
      | cons _ _ => cases hsz

/-- **A one-shard hiding batch that the ideal conclusion does not reject satisfies the statement
of the shard.** If the preamble has the single header `hdr`, the batch has the proof `proof` in
position `0`, and for some log `l` and oracle `f` the batch does not violate its constraints or
its lookup balance (`BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk`), then
`OneShardStatementHoldsFieldZk` holds, at the lookup challenges of the batch under `f` and the
accumulators of the proof. -/
theorem oneShardStatementHoldsFieldZk_of_not_violates {F EF D K S : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    [DecidableEq D] [DecidableEq F] [DecidableEq EF] {s₀ : D} {M : StarkModel F EF K}
    {sys : System F D} {prm : HidingParams} {θ : ℝ} {sw : ℕ} {fslots slots width : ℕ}
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x} {a : BAttemptPrunedZk F EF D S}
    {hdr : ShardHeader F D}
    {proof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))}
    (hhdr : a.preamble.headers = #[hdr]) (hproof : a.proofs[0]? = some proof)
    (h : ¬ BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ M sys prm θ sw l f a) :
    OneShardStatementHoldsFieldZk M sys a.preamble := by
  have hh0 : a.preamble.headers[0]? = some hdr := by
    rw [hhdr]
    simp
  have hs : SingleShardSoundJZk M sys prm θ (tupleOkZk M sys prm θ)
      (M.baseRows (unsaltCom sw (spongeCommittedRow l))) a.preamble hdr proof
      (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
      (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2 := by
    by_contra hns
    exact h ⟨hdr, proof, hh0, hproof, trivial, hns⟩
  obtain ⟨V, ⟨hdeg, -⟩, hok, hbal⟩ := hs
  exact ⟨hdr, hhdr, V,
    (viewOfProofZk M hdr proof (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
      (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2).β,
    (viewOfProofZk M hdr proof (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
      (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2).γ,
    M.ext.toModel (viewOfProofZk M hdr proof (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
      (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2).acc0,
    (viewOfProofZk M hdr proof (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
      (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2).accs.map M.ext.toModel,
    hdeg, fun i r hr z hz => zeros_of_tupleOkZk hok i hr hz, hbal⟩

/-- **For plain zeros, the statement of a one-shard hiding batch enforces every zero on every
row of the fixed and main coordinates**, without challenges. -/
theorem OneShardStatementHoldsFieldZk.plain {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
    [DecidableEq F] [DecidableEq EF] {M : StarkModel F EF K} {sys : System F D}
    {pre : BatchPreamble F D} (h : OneShardStatementHoldsFieldZk M sys pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) :
    OneShardStatementHoldsFieldPlainZk M sys pre := by
  obtain ⟨hdr, hhdr, V, β, γ, acc0, accs, hdeg, hzero, hbal⟩ := h
  refine ⟨hdr, hhdr, V, hdeg, fun i r hr z hz => ?_, hbal⟩
  obtain ⟨k, hnodes, hzeros⟩ :=
    Admissible.constraintsPlainOk_sound_getD hplainC (activeIndices hdr.active)[i]
  have hzk := hzeros z hz
  obtain ⟨hpre, hmain⟩ := colsOfTuple_projTuple1
    (sys.circuits.getD (activeIndices hdr.active)[i] default) 0 0 (V i)
  refine (getD_sweep_congr_of_plain _ _ k hnodes ?_ hzk).trans (hzero i r hr z hz)
  exact ⟨by simp only [pointRow, hpre], by simp only [pointRow, hpre],
    by simp only [pointRow, hmain], by simp only [pointRow, hmain], rfl, rfl, rfl⟩

end Cryptix.CertiFRI.Exec.Stark

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- **An accepted hiding batch check of a variable-arity profile of one shard has one header and
one proof.** -/
theorem single_of_batchCheckZkOf {P : Profile} {G : DomainSep.KeyedInput → Digest} {key : ZkKey}
    {sys : System Goldilocks Digest} {b : ZkBatch} (hma : P.multiArity = true)
    (hshards1 : P.bounds.shards = 1) (h : P.batchCheckZkOf G key sys b = true) :
    ∃ (hdr : ShardHeader Goldilocks Digest) (proof : ZkShardProof),
      b.preamble.headers = #[hdr] ∧ b.proofs[0]? = some proof := by
  simp only [Profile.batchCheckZkOf, Profile.verifyBatchZkOf, hma, ↓reduceIte,
    Bool.and_eq_true] at h
  obtain ⟨hpre, hv⟩ := h
  have hpre' : (Admissible.batchCoveredOk P.bounds b &&
      ((!P.rejectInactivePreprocessed || Admissible.fixedActiveOk sys b.preamble)
        && P.powWitnessesCanonicalZk b)) = true := hpre
  have hcov : Admissible.batchCoveredOk P.bounds b = true := (Bool.and_eq_true_iff.mp hpre').1
  have hle : b.preamble.headers.size ≤ P.bounds.shards := (Admissible.batchCoveredOk_spec hcov).1
  unfold verifyBatchTensorMultiArityZk at hv
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hv
  obtain ⟨⟨hne, hsz⟩, -⟩ := hv
  have hsz' : b.preamble.headers.size = b.proofs.size := hsz
  have h1 : b.preamble.headers.size = 1 := by omega
  obtain ⟨hdr, hh⟩ : ∃ hdr, b.preamble.headers[0]? = some hdr :=
    ⟨_, Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨proof, hp⟩ : ∃ proof, b.proofs[0]? = some proof :=
    ⟨_, Array.getElem?_eq_getElem (by omega)⟩
  exact ⟨hdr, proof, array_eq_singleton_of_size_one_zk h1 hh, hp⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard,
with the statement of the shard and lookup balance in the field, charging the squeeze queries.**
The hypotheses of `verifyBytesZk_soundness_v6zk_oneShard_sq`; the event is that
`Profile.verifyBytesZkOf P G` accepts, against an oracle agreeing with the final log, while the
decoded preamble does not satisfy `OneShardStatementHoldsFieldZk`. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_field_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = 4)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldZk starkModel sys
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_soundness_v6zk_oneShard_sq hk hs hfriP hshards1
    hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun l' f => ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  obtain ⟨-, b, hb, hchk⟩ := verifyBytesZkOf_batchCheck hk hs hacc
  have hbo : zkBatchOf (output out.1).2.2 = b := by simp [zkBatchOf, hb]
  obtain ⟨hdr, proof, hhdr, hproof⟩ := single_of_batchCheckZkOf hma hshards1 hchk
  rw [hbo] at hbad ⊢
  by_contra hnv
  exact hbad (oneShardStatementHoldsFieldZk_of_not_violates hhdr hproof hnv)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard,
with every zero enforced on every row and lookup balance in the field, charging the squeeze
queries**, for a key whose zeros are plain (`Admissible.constraintsPlainOk`): the event is that
an accepted batch fails `OneShardStatementHoldsFieldPlainZk`. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_plain_field_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = 4)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainZk starkModel sys
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_field_sq hk hs hfriP
    hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hF => hE.2 (hF.plain hplainC)⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesZkSound
