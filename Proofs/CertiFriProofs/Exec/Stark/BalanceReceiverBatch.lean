import CertiFriProofs.Exec.Stark.BalanceIntBatch
import CertiFriProofs.Exec.Stark.JohnsonLookups
import CertiFriProofs.Exec.Stark.Meaning
import CertiFriProofs.Theory.Stark.Booleanity
import CertiFriProofs.Theory.Stark.ChannelArity
import CertiFriProofs.Theory.Stark.FixedTable

/-!
# Table balance of the lookup messages of a batch

The lookup theorems conclude that the lookup messages of an accepted batch are
balanced in the field: `Balanced (allItems …)` for the unique-decoding
theorems (`BatchLookupsBalanced` and its tensor, pruned and multi-arity
counterparts), and `Balanced (itemsJ …)` for the tuple of the Johnson ball
that the joint-witness theorems produce
(`Exec/Stark/JohnsonLookupsSoundness.lean`). This file turns these into table
balance (`TableBalanceBy`, `Theory/Stark/BalanceReceiver.lean`): lookups
classified as senders, with small integer multiplicities, against lookups
classified as table receivers, with multiplicities the prover chooses.

## Contents

* `allItemsT`, `map_snd_allItemsT`: the messages of a preamble tagged with
  their role by a classification `recv` of the lookups of each circuit.
  `intLift_senders_allItemsT`: the senders have an integer lift within
  `itemWeightBound` when they are bounded on the rows of the decoded columns.
* `tableBalanceBy_allItems`, `tableBalance_allItems`: field balance of the
  messages of a preamble within the bounds, with `itemWeightBound < p`, gives
  table balance by fingerprint polynomial, and by message when the first `k`
  arguments of every message fix its length.
* `checkedRecv cw isOne w`: the classification of `lookupRecv`
  (`Theory/Stark/LookupRoles.lean`) with the boolean columns that the zeros of
  each circuit force (`boolZeroCols`, `Theory/Stark/Booleanity.lean`).
  `unitWeight`, `constLift_unitWeight`: the constants `0`, `1` and `-1`, with
  their weights, for any refinement.
* `tableBalance_allItems_of_checks`: table balance by message for the checked
  classification, the arity checks of `Theory/Stark/ChannelArity.lean`, and
  booleanity on the rows. `boolCols_headerRows_of_not_constraintFail`: the
  booleanity from the constraint conclusion of the unique-decoding theorems.
  `tableBalance_of_batchLookupsBalanced`: the statement for the conclusion of
  `soundness_verifyBatch_lookups`.
* `sent_eq_received_allItems_of_nodup`: when the messages of the receivers are
  pairwise distinct, an integer lift of the messages of the batch, up to
  order, is balanced message by message and the multisets of messages sent and
  received are equal.
* `itemsJT`, `map_snd_itemsJT`, `tableBalance_itemsJ_of_checks`: the same
  for the messages of a tuple of the Johnson ball, with the booleanity from
  its constraints (`boolCols_colsPlainRow_of_not_circCFail`).
  `sent_eq_received_itemsJ_of_fixedTable`: for a table on the fixed trace
  that passes `fixedTableOk`, integer balance by message.

## What a system must still supply

* The weight bound `itemWeightBound sys B w wmsg < p` and the bounds on the
  preamble messages (`hmsg`).
* For the distinct-entry conclusions, the distinctness of the messages of the
  receivers of the whole batch. For a table on the fixed trace,
  `fixedTableOk` gives it for one circuit on rows whose decoded fixed columns
  are the images of the key's fixed trace (`hrows`); that the decoded fixed
  columns are those of the key is a property of the key's commitment that is
  not proved here. Across shards a table that is active in two shards repeats
  its entries, and only the counting statement holds. For a table on the main
  trace distinctness is a property of the prover's trace, which the circuit
  must force by its constraints; there is no check for it here.
-/

namespace CertiFri.Exec.Stark

open CertiFri CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Oracle CertiFri.PcsRbr
  Polynomial

variable {F EF D K : Type}

/-! ## Constants of weight at most one -/

section Unit

variable [FieldOps F]

/-- The weights of the constants `0`, `1` and `-1`: `0`, `1` and `1`. -/
def unitWeight (c : F) : Option ℕ :=
  if c == 0 then some 0 else if c == 1 then some 1 else if c == -1 then some 1 else none

/-- The weights of `unitWeight` are sound for any refinement. -/
theorem constLift_unitWeight [Field K] (r : Refines F K) : ConstLift r.toModel unitWeight := by
  intro c x hx
  unfold unitWeight at hx
  split at hx
  · next h0 =>
    obtain rfl := (Option.some.inj hx).symm
    exact ⟨0, by rw [(r.beq_iff _ _).mp h0, r.map_zero, Int.cast_zero], le_rfl⟩
  · split at hx
    · next h1 =>
      obtain rfl := (Option.some.inj hx).symm
      exact ⟨1, by rw [(r.beq_iff _ _).mp h1, r.map_one, Int.cast_one], le_rfl⟩
    · split at hx
      · next hm =>
        obtain rfl := (Option.some.inj hx).symm
        exact ⟨-1, by rw [(r.beq_iff _ _).mp hm, r.map_neg, r.map_one, Int.cast_neg,
          Int.cast_one], le_rfl⟩
      · cases hx

/-- The test for the constant one recognises only images of one. -/
theorem isOne_beq [Field K] (r : Refines F K) :
    ∀ c : F, (c == 1) = true → r.toModel c = 1 :=
  fun _ h => ((r.beq_iff _ _).mp h).trans r.map_one

end Unit

/-! ## The messages of a preamble, tagged -/

section Batch

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D]

/-- The classification of the lookups of every circuit by the weight analysis
with the constants of `cw` and the boolean columns that the zeros of the
circuit force: a lookup is a receiver unless the analysis bounds its
multiplicity by `w c`. -/
def checkedRecv (cw : F → Option ℕ) (isOne : F → Bool) (w : Circuit F → ℕ) (c : Circuit F) :
    Lookup → Bool :=
  lookupRecv cw (boolZeroCols isOne c.graph) c (w c)

variable (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (com : Compiled.Committed K D)

/-- The lookup messages of a preamble, `allItems`, each tagged with its role:
the lookups of each circuit `c` as `recv c` classifies them; claims and
messages of the preamble are senders. -/
noncomputable def allItemsT (recv : Circuit F → Lookup → Bool) (pre : BatchPreamble F D) :
    List (Bool × K × List K) :=
  batchMsgsT M.base.toModel sys recv (headerRows M sys θ com) pre

/-- Without the tags, the lookup messages of a preamble. -/
theorem map_snd_allItemsT (recv : Circuit F → Lookup → Bool) (pre : BatchPreamble F D) :
    (allItemsT M sys θ com recv pre).map Prod.snd = allItems M sys θ com pre := by
  rw [allItems_eq_batchMsgs]
  exact map_snd_batchMsgsT _ _ _ _ _

variable {M sys θ com}

/-- **The senders of a preamble have a small integer lift.** For a preamble
within the bounds, on whose rows the senders of every active circuit `c` are
bounded by `w c`, and whose messages have multiplicities that are images of
integers of absolute value at most `wmsg`, the senders have an integer lift
within `itemWeightBound`. -/
theorem intLift_senders_allItemsT {B : Bounds} {pre : BatchPreamble F D}
    {recv : Circuit F → Lookup → Bool} {w : Circuit F → ℕ} {wmsg : ℕ} (hpre : PreOk sys B pre)
    (hrow : ∀ h ∈ pre.headers.toList, ∀ p ∈ (activeIndices h.active).zipIdx,
      ∀ r < 2 ^ h.logDegrees.getD p.2 0,
        (sys.circuits.getD p.1 default).SendersBoundedAt M.base.toModel
          (recv (sys.circuits.getD p.1 default)) (w (sys.circuits.getD p.1 default))
          (headerRows M sys θ com h p r))
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg) :
    IntLift (sendersOf (allItemsT M sys θ com recv pre)) (itemWeightBound sys B w wmsg) :=
  intLift_senders_batchMsgsT M.base.toModel sys recv (headerRows M sys θ com) pre hpre.shards
    (fun h hh =>
      ⟨(hpre.header h (Array.mem_toList_iff.mp hh)).active,
        (hpre.header h (Array.mem_toList_iff.mp hh)).logDegree_le,
        (hpre.header h (Array.mem_toList_iff.mp hh)).claims⟩)
    hrow hpre.messages hmsg

/-- **Table balance of a preamble, by fingerprint.** If the lookup messages of
a preamble within the bounds are balanced in a field of characteristic `p`, the
senders of every circuit `c` (as `recv c` classifies its lookups) are bounded
by `w c` on the rows, those of the preamble messages by `wmsg`, and the weight
bound is below `p`, then the senders have an integer lift `S` within the
weight bound such that every fingerprint the senders use with a nonzero net
multiplicity is that of a receiver's message, and the receivers of a
fingerprint have multiplicities adding up to minus the image of its net sender
multiplicity. -/
theorem tableBalanceBy_allItems {p : ℕ} [CharP K p] {B : Bounds} {pre : BatchPreamble F D}
    {recv : Circuit F → Lookup → Bool} {w : Circuit F → ℕ} {wmsg : ℕ}
    (hbal : Balanced (allItems M sys θ com pre)) (hpre : PreOk sys B pre)
    (hrow : ∀ h ∈ pre.headers.toList, ∀ p ∈ (activeIndices h.active).zipIdx,
      ∀ r < 2 ^ h.logDegrees.getD p.2 0,
        (sys.circuits.getD p.1 default).SendersBoundedAt M.base.toModel
          (recv (sys.circuits.getD p.1 default)) (w (sys.circuits.getD p.1 default))
          (headerRows M sys θ com h p r))
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg)
    (hlt : itemWeightBound sys B w wmsg < p) :
    ∃ S : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) = sendersOf (allItemsT M sys θ com recv pre) ∧
      (S.map fun it => it.1.natAbs).sum ≤ itemWeightBound sys B w wmsg ∧
      TableBalanceBy hornerPoly S (receiversOf (allItemsT M sys θ com recv pre)) :=
  exists_tableBalanceBy hornerPoly
    (by rw [map_snd_allItemsT]; exact fieldBalancedBy_of_balanced hbal)
    (intLift_senders_allItemsT hpre hrow hmsg) hlt

/-- **Table balance of a preamble, by message.** Under the hypotheses of
`tableBalanceBy_allItems`, if the first `k` arguments of every message fix its
length, every message the senders send with a nonzero net multiplicity is the
message of a receiver, and the receivers of a message have multiplicities
adding up to minus the image of its net sender multiplicity. -/
theorem tableBalance_allItems {p : ℕ} [CharP K p] {B : Bounds} {pre : BatchPreamble F D}
    {recv : Circuit F → Lookup → Bool} {w : Circuit F → ℕ} {wmsg : ℕ}
    (hbal : Balanced (allItems M sys θ com pre)) (hpre : PreOk sys B pre)
    (hrow : ∀ h ∈ pre.headers.toList, ∀ p ∈ (activeIndices h.active).zipIdx,
      ∀ r < 2 ^ h.logDegrees.getD p.2 0,
        (sys.circuits.getD p.1 default).SendersBoundedAt M.base.toModel
          (recv (sys.circuits.getD p.1 default)) (w (sys.circuits.getD p.1 default))
          (headerRows M sys θ com h p r))
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg)
    (hlt : itemWeightBound sys B w wmsg < p) (k : ℕ) (arity : List K → ℕ)
    (harity : ∀ it ∈ allItems M sys θ com pre, HasArity k arity it.2) :
    ∃ S : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) = sendersOf (allItemsT M sys θ com recv pre) ∧
      (S.map fun it => it.1.natAbs).sum ≤ itemWeightBound sys B w wmsg ∧
      TableBalanceBy id S (receiversOf (allItemsT M sys θ com recv pre)) :=
  exists_tableBalance_of_hasArity
    (by rw [map_snd_allItemsT]; exact fieldBalancedBy_of_balanced hbal)
    (intLift_senders_allItemsT hpre hrow hmsg) hlt k arity fun it hit =>
      harity it.2 (by rw [← map_snd_allItemsT M sys θ com recv]; exact List.mem_map_of_mem hit)

/-- **Table balance of a preamble, from the checks.** For the classification
`checkedRecv` (senders are the lookups whose multiplicity the weight analysis
bounds by `w c`, with the constants of `cw` and the boolean columns that the
zeros of the circuit force), a system and a preamble that pass the arity
checks of `chans`, and rows on which the columns forced boolean are boolean:
if the lookup messages of a preamble within the bounds are balanced in a field
of characteristic `p`, the preamble messages are bounded by `wmsg` and the
weight bound is below `p`, then the senders have an integer lift `S` such that
every message the senders send with a nonzero net multiplicity is the message
of a receiver, and the receivers of a message have multiplicities adding up to
minus the image of its net sender multiplicity. -/
theorem tableBalance_allItems_of_checks {p : ℕ} [CharP K p] {B : Bounds}
    {pre : BatchPreamble F D} {cw : F → Option ℕ} {w : Circuit F → ℕ} {wmsg : ℕ}
    {chans : List (F × ℕ)} (hbal : Balanced (allItems M sys θ com pre)) (hpre : PreOk sys B pre)
    (hc : ConstLift M.base.toModel cw)
    (hbool : ∀ h ∈ pre.headers.toList, ∀ p ∈ (activeIndices h.active).zipIdx,
      ∀ r < 2 ^ h.logDegrees.getD p.2 0,
        BoolCols (boolZeroCols (· == 1) (sys.circuits.getD p.1 default).graph)
          (headerRows M sys θ com h p r))
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg)
    (hlt : itemWeightBound sys B w wmsg < p) (hsys : systemArityOk chans sys = true)
    (hprea : preambleArityOk chans pre = true) :
    ∃ S : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) =
        sendersOf (allItemsT M sys θ com (checkedRecv cw (· == 1) w) pre) ∧
      (S.map fun it => it.1.natAbs).sum ≤ itemWeightBound sys B w wmsg ∧
      TableBalanceBy id S (receiversOf (allItemsT M sys θ com (checkedRecv cw (· == 1) w) pre)) :=
  tableBalance_allItems hbal hpre
    (fun h hh p hp r hr => Circuit.sendersBoundedAt_lookupRecv _ _ hc (hbool h hh p hp r hr))
    hmsg hlt 1 (chanArity M.base.toModel chans) (by
      rw [allItems_eq_batchMsgs]
      exact hasArity_batchMsgs M.base.toModel M.base.beq_iff hsys hprea _)

/-- **Messages sent are the messages received, for distinct table messages.**
Under the hypotheses of `tableBalance_allItems`, if the messages of the
receivers are pairwise distinct, the lookup messages of the preamble have,
up to order, an integer lift that is balanced message by message: the multiset
of the messages sent is that of the messages received. The receivers take
minus the net sender multiplicity of their message. -/
theorem sent_eq_received_allItems_of_nodup {p : ℕ} [CharP K p] {B : Bounds}
    {pre : BatchPreamble F D} {recv : Circuit F → Lookup → Bool} {w : Circuit F → ℕ}
    {wmsg : ℕ} (hbal : Balanced (allItems M sys θ com pre)) (hpre : PreOk sys B pre)
    (hrow : ∀ h ∈ pre.headers.toList, ∀ p ∈ (activeIndices h.active).zipIdx,
      ∀ r < 2 ^ h.logDegrees.getD p.2 0,
        (sys.circuits.getD p.1 default).SendersBoundedAt M.base.toModel
          (recv (sys.circuits.getD p.1 default)) (w (sys.circuits.getD p.1 default))
          (headerRows M sys θ com h p r))
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg)
    (hlt : itemWeightBound sys B w wmsg < p) (k : ℕ) (arity : List K → ℕ)
    (harity : ∀ it ∈ allItems M sys θ com pre, HasArity k arity it.2)
    (hnodup : ((receiversOf (allItemsT M sys θ com recv pre)).map Prod.snd).Nodup) :
    ∃ zs : List (ℤ × List K),
      (zs.map fun it => ((it.1 : K), it.2)).Perm (allItems M sys θ com pre) ∧
      IntBalancedBy id zs ∧ sentMsgs zs = receivedMsgs zs := by
  obtain ⟨S, hS, -, htab⟩ := tableBalance_allItems hbal hpre hrow hmsg hlt k arity harity
  obtain ⟨hmap, hid, hsent⟩ := htab.sent_eq_received_of_nodup hnodup
  refine ⟨_, ?_, hid, hsent⟩
  rw [hmap, hS, ← map_snd_allItemsT M sys θ com recv]
  exact perm_senders_append_receivers _

/-- **Table balance for an accepted batch.** The conclusion of
`soundness_verifyBatch_lookups` (`BatchLookupsBalanced`) for a preamble within
the bounds, with the hypotheses of `tableBalance_allItems_of_checks` on the
committed rows of the log, gives table balance by message. -/
theorem tableBalance_of_batchLookupsBalanced [DecidableEq D] [DecidableEq F]
    [DecidableEq EF] {p : ℕ} [CharP K p] {slots width : ℕ} (θ : ℝ) (B : Bounds)
    {l : Log (SAns F EF D K slots width)} {a : BAttempt F EF D} {cw : F → Option ℕ}
    {w : Circuit F → ℕ} {wmsg : ℕ} {chans : List (F × ℕ)}
    (hbal : BatchLookupsBalanced M sys θ B l a) (hpre : PreOk sys B a.preamble)
    (hc : ConstLift M.base.toModel cw)
    (hbool : ∀ h ∈ a.preamble.headers.toList, ∀ p ∈ (activeIndices h.active).zipIdx,
      ∀ r < 2 ^ h.logDegrees.getD p.2 0,
        BoolCols (boolZeroCols (· == 1) (sys.circuits.getD p.1 default).graph)
          (headerRows M sys θ (M.baseRows (readMsg B (batchFirstMessage sys a.preamble :
            RawMsg F EF D) (committedRow l)).2) h p r))
    (hmsg : ∀ m ∈ a.preamble.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg)
    (hlt : itemWeightBound sys B w wmsg < p) (hsys : systemArityOk chans sys = true)
    (hprea : preambleArityOk chans a.preamble = true) :
    ∃ S : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) =
        sendersOf (allItemsT M sys θ (M.baseRows (readMsg B (batchFirstMessage sys a.preamble :
          RawMsg F EF D) (committedRow l)).2) (checkedRecv cw (· == 1) w) a.preamble) ∧
      (S.map fun it => it.1.natAbs).sum ≤ itemWeightBound sys B w wmsg ∧
      TableBalanceBy id S (receiversOf (allItemsT M sys θ (M.baseRows (readMsg B
        (batchFirstMessage sys a.preamble : RawMsg F EF D) (committedRow l)).2)
        (checkedRecv cw (· == 1) w) a.preamble)) :=
  tableBalance_allItems_of_checks hbal hpre hc hbool hmsg hlt hsys hprea

end Batch

/-! ## Booleanity from the constraints -/

section Bool

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] {M : StarkModel F EF K} {sys : System F D} {θ : ℝ} {com : Compiled.Committed K D}

/-- **Booleanity on the rows of a shard, from the constraints.** If no
constraint of the proof of a shard fails, for the main traces of its header,
then on every row of every active circuit the columns that the zeros of the
circuit force boolean are `0` or `1`, on the rows `allItems` reads. -/
theorem boolCols_headerRows_of_not_constraintFail {h : ShardHeader F D} {stage2 quot : D}
    {β γ acc0 : K} {accs : Array K}
    (hfail : ¬ ConstraintFail M sys θ com h.active h.logDegrees h.stage1Commit stage2 quot β γ
      acc0 accs) {p : ℕ × ℕ} (hp : p ∈ (activeIndices h.active).zipIdx) {r : ℕ}
    (hr : r < 2 ^ h.logDegrees.getD p.2 0) :
    BoolCols (boolZeroCols (· == 1) (sys.circuits.getD p.1 default).graph)
      (headerRows M sys θ com h p r) := by
  refine BoolCols.of_rowAgree (fun col hcol => source_ne_stage2_of_boolZeroCols hcol)
    (v := pointRow (sys.circuits.getD p.1 default) (2 ^ h.logDegrees.getD p.2 0)
      (M.gen (h.logDegrees.getD p.2 0))
      (shardCols M sys θ com h.active h.logDegrees h.stage1Commit stage2 quot p.2 p.1)
      (shardPublics M β γ acc0 accs p.2) (M.gen (h.logDegrees.getD p.2 0) ^ r))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
  refine boolCols_boolZeroCols (isOne_beq M.base) fun z hz => ?_
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hz
  by_contra hne
  refine hfail ⟨p, hp, r, hr, i, ?_⟩
  rw [rowVals, getD_constraintVals_zero _ _ _ _ _ _ hi,
    Array.getD_eq_getD_getElem? (xs := (sys.circuits.getD p.1 default).graph.zeros),
    Array.getElem?_eq_getElem hi, Option.getD_some]
  exact hne

end Bool

/-! ## The messages of a tuple of the Johnson ball -/

section Johnson

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] (M : StarkModel F EF K) (sys : System F D)

/-- The lookup messages of a stage-1 tuple of a one-circuit shard, `itemsJ`,
each tagged with its role: the lookups of the circuit as `recv` classifies
them; claims and batch messages are senders. -/
noncomputable def itemsJT (recv : Lookup → Bool) (pre : BatchPreamble F D) (hdr : ShardHeader F D)
    (p : ℕ × ℕ) (s : Fin (w1 (sys.circuits.getD p.1 default)) → K[X]) :
    List (Bool × K × List K) :=
  (hdr.claims.toList.map fun c => (false, (1 : K), c.toList.map M.base.toModel)) ++
    circuitMsgsT M.base.toModel (sys.circuits.getD p.1 default) recv
      (fun r => colsPlainRow M sys hdr.logDegrees p
        (colsOfTuple (sys.circuits.getD p.1 default) 0 s) r)
      (2 ^ hdr.logDegrees.getD p.2 0) ++
    pre.messages.toList.map fun m =>
      (false, M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)

omit [DecidableEq K] [Inhabited D] in
/-- Without the tags, the messages of a stage-1 tuple. -/
theorem map_snd_itemsJT (recv : Lookup → Bool) (pre : BatchPreamble F D) (hdr : ShardHeader F D)
    (p : ℕ × ℕ) (s : Fin (w1 (sys.circuits.getD p.1 default)) → K[X]) :
    (itemsJT M sys recv pre hdr p s).map Prod.snd = itemsJ M sys pre hdr p s := by
  simp only [itemsJT, itemsJ, List.map_append, map_snd_circuitMsgsT, List.map_map]
  rfl

omit [DecidableEq K] [Inhabited D] in
/-- The receivers of a stage-1 tuple are those of its circuit. -/
theorem receiversOf_itemsJT (recv : Lookup → Bool) (pre : BatchPreamble F D)
    (hdr : ShardHeader F D) (p : ℕ × ℕ) (s : Fin (w1 (sys.circuits.getD p.1 default)) → K[X]) :
    receiversOf (itemsJT M sys recv pre hdr p s) =
      receiversOf (circuitMsgsT M.base.toModel (sys.circuits.getD p.1 default) recv
        (fun r => colsPlainRow M sys hdr.logDegrees p
          (colsOfTuple (sys.circuits.getD p.1 default) 0 s) r)
        (2 ^ hdr.logDegrees.getD p.2 0)) := by
  rw [itemsJT, receiversOf_append, receiversOf_append, receiversOf_map_false,
    receiversOf_map_false, List.nil_append, List.append_nil]

variable {M sys}

omit [Inhabited D] in
/-- **Booleanity on the rows of a tuple, from its constraints.** If no
constraint of circuit `p` fails on the columns of a tuple `w` of its Johnson
ball, then on every row the columns that the zeros of the circuit force boolean
are `0` or `1`, on the rows its stage-1 projection's messages are read off. -/
theorem boolCols_colsPlainRow_of_not_circCFail {logDegrees : Array ℕ} {β γ acc0 : K}
    {accs : Array K} {p : ℕ × ℕ} {w : Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hfail : ¬ CircCFail M sys logDegrees β γ acc0 accs p
      (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) w))
    {r : ℕ} (hr : r < 2 ^ logDegrees.getD p.2 0) :
    BoolCols (boolZeroCols (· == 1) (sys.circuits.getD p.1 default).graph)
      (colsPlainRow M sys logDegrees p
        (colsOfTuple (sys.circuits.getD p.1 default) 0
          (projTuple1 (sys.circuits.getD p.1 default) w)) r) := by
  obtain ⟨hpre, hmain⟩ := colsOfTuple_projTuple1 (sys.circuits.getD p.1 default) 0
    (qwOf M (sys.circuits.getD p.1 default)) w
  refine BoolCols.of_rowAgree (fun col hcol => source_ne_stage2_of_boolZeroCols hcol)
    (v := pointRow (sys.circuits.getD p.1 default) (2 ^ logDegrees.getD p.2 0)
      (M.gen (logDegrees.getD p.2 0))
      (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) w)
      (shardPublics M β γ acc0 accs p.2) (M.gen (logDegrees.getD p.2 0) ^ r))
    ⟨by simp only [colsPlainRow, pointRow, hpre], by simp only [colsPlainRow, pointRow, hpre],
      by simp only [colsPlainRow, pointRow, hmain], by simp only [colsPlainRow, pointRow, hmain],
      rfl, rfl, rfl⟩ ?_
  refine boolCols_boolZeroCols (isOne_beq M.base) fun z hz => ?_
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hz
  by_contra hne
  refine hfail ⟨r, hr, i, ?_⟩
  rw [circRowVals, getD_constraintVals_zero _ _ _ _ _ _ hi,
    Array.getD_eq_getD_getElem? (xs := (sys.circuits.getD p.1 default).graph.zeros),
    Array.getElem?_eq_getElem hi, Option.getD_some]
  exact hne

omit [DecidableEq K] [Inhabited D] in
/-- The messages of a stage-1 tuple have their arity, for a system and a
preamble that pass the arity checks. -/
theorem hasArity_itemsJT {chans : List (F × ℕ)} (hsys : systemArityOk chans sys = true)
    {pre : BatchPreamble F D} (hprea : preambleArityOk chans pre = true) {hdr : ShardHeader F D}
    (hhdr : hdr ∈ pre.headers) (recv : Lookup → Bool) (p : ℕ × ℕ)
    (s : Fin (w1 (sys.circuits.getD p.1 default)) → K[X]) :
    ∀ it ∈ itemsJT M sys recv pre hdr p s,
      HasArity 1 (chanArity M.base.toModel chans) it.2.2 := by
  rw [systemArityOk, Bool.and_eq_true] at hsys
  rw [preambleArityOk, Bool.and_eq_true] at hprea
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · rcases List.mem_append.mp hit with hit | hit
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
      exact hasArity_of_argsArityOk M.base.toModel M.base.beq_iff hsys.1
        (Array.all_eq_true_iff_forall_mem.mp
          (Array.all_eq_true_iff_forall_mem.mp hprea.1 hdr hhdr) c (Array.mem_toList_iff.mp hc))
    · exact hasArity_circuitMsgsT M.base.toModel M.base.beq_iff hsys.1
        (circuitArityOk_getD hsys.2 p.1) _ _ _ it hit
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
    exact hasArity_of_argsArityOk M.base.toModel M.base.beq_iff hsys.1
      (Array.all_eq_true_iff_forall_mem.mp hprea.2 m (Array.mem_toList_iff.mp hm))

omit [Inhabited D] in
/-- **Table balance for a tuple of the Johnson ball, from the checks.** Let
`w` be a tuple of the Johnson ball of the active circuit `p` of a header of a
preamble within the bounds, on whose columns no constraint of the circuit
fails and whose stage-1 messages are balanced in a field of characteristic `p`
(the witness of `soundness_verifyBatchTensor{,MultiArity}PrunedSpongeJBL`).
For the classification `checkedRecv`, with sound constant weights, a system and
a preamble that pass the arity checks, preamble messages bounded by `wmsg` and
`claims + 2 ^ maxLogDegree * lookups * w c + messages * wmsg < p`, the senders
have an integer lift `S` such that every message they send with a nonzero net
multiplicity is the message of a receiver, and the receivers of a message have
multiplicities adding up to minus the image of its net sender
multiplicity. -/
theorem tableBalance_itemsJ_of_checks {char : ℕ} [CharP K char] {B : Bounds}
    {pre : BatchPreamble F D} {hdr : ShardHeader F D} (hpre : PreOk sys B pre)
    (hhdr : hdr ∈ pre.headers) {p : ℕ × ℕ} {cw : F → Option ℕ} {wc wmsg : ℕ}
    {chans : List (F × ℕ)} {β γ acc0 : K} {accs : Array K}
    {w : Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hfail : ¬ CircCFail M sys hdr.logDegrees β γ acc0 accs p
      (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) w))
    (hbal : Balanced (itemsJ M sys pre hdr p (projTuple1 (sys.circuits.getD p.1 default) w)))
    (hc : ConstLift M.base.toModel cw)
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg)
    (hlt : B.claims + 2 ^ sys.maxLogDegree *
      ((sys.circuits.getD p.1 default).graph.lookups.size * wc) + B.messages * wmsg < char)
    (hsys : systemArityOk chans sys = true) (hprea : preambleArityOk chans pre = true) :
    ∃ S : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) =
        sendersOf (itemsJT M sys (lookupRecv cw (boolZeroCols (· == 1)
          (sys.circuits.getD p.1 default).graph) (sys.circuits.getD p.1 default) wc) pre hdr p
          (projTuple1 (sys.circuits.getD p.1 default) w)) ∧
      TableBalanceBy id S (receiversOf (itemsJT M sys (lookupRecv cw (boolZeroCols (· == 1)
          (sys.circuits.getD p.1 default).graph) (sys.circuits.getD p.1 default) wc) pre hdr p
          (projTuple1 (sys.circuits.getD p.1 default) w))) := by
  have hok := hpre.header hdr hhdr
  -- The senders: the claims, the circuit's senders and the batch messages.
  have hlift : IntLift (sendersOf (itemsJT M sys (lookupRecv cw (boolZeroCols (· == 1)
      (sys.circuits.getD p.1 default).graph) (sys.circuits.getD p.1 default) wc) pre hdr p
      (projTuple1 (sys.circuits.getD p.1 default) w)))
      (B.claims + 2 ^ sys.maxLogDegree *
        ((sys.circuits.getD p.1 default).graph.lookups.size * wc) + B.messages * wmsg) := by
    rw [itemsJT, sendersOf_append, sendersOf_append, sendersOf_map_false, sendersOf_map_false]
    refine IntLift.append (IntLift.append ?_ ?_) ?_
    · refine (intLift_of_forall _ 1 fun it hit => ?_).mono ?_
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hit
        exact ⟨1, Int.cast_one.symm, le_refl _⟩
      · rw [List.length_map, Array.length_toList, Nat.mul_one]
        exact hok.claims
    · exact (intLift_senders_circuitMsgsT _ _ _ _ _ _ fun r hr =>
        Circuit.sendersBoundedAt_lookupRecv _ _ hc
          (boolCols_colsPlainRow_of_not_circCFail hfail hr)).mono
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hok.logDegree_le _)))
    · refine (intLift_of_forall _ wmsg fun it hit => ?_).mono ?_
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
        exact hmsg m hm
      · rw [List.length_map, Array.length_toList]
        exact Nat.mul_le_mul_right _ hpre.messages
  obtain ⟨S, hS, -, htab⟩ := exists_tableBalance_of_hasArity
    (by rw [map_snd_itemsJT]; exact fieldBalancedBy_of_balanced hbal) hlift hlt 1
    (chanArity M.base.toModel chans) (hasArity_itemsJT hsys hprea hhdr _ p _)
  exact ⟨S, hS, htab⟩

omit [Inhabited D] in
/-- **Integer balance for a fixed table, Johnson ball.** Under the hypotheses of
`tableBalance_itemsJ_of_checks`, if the circuit passes `fixedTableOk` on the
fixed trace `fixed`, has at most `|fixed|` rows, and its decoded fixed columns
are on every row the images of the rows of `fixed`, then the stage-1 messages
of the tuple have, up to order, an integer lift that is balanced message by
message: the multiset of the messages sent is that of the messages
received. -/
theorem sent_eq_received_itemsJ_of_fixedTable {char : ℕ} [CharP K char] {B : Bounds}
    {pre : BatchPreamble F D} {hdr : ShardHeader F D} (hpre : PreOk sys B pre)
    (hhdr : hdr ∈ pre.headers) {p : ℕ × ℕ} {cw : F → Option ℕ} {wc wmsg : ℕ}
    {chans : List (F × ℕ)} {β γ acc0 : K} {accs : Array K}
    {w : Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hfail : ¬ CircCFail M sys hdr.logDegrees β γ acc0 accs p
      (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) w))
    (hbal : Balanced (itemsJ M sys pre hdr p (projTuple1 (sys.circuits.getD p.1 default) w)))
    (hc : ConstLift M.base.toModel cw)
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg)
    (hlt : B.claims + 2 ^ sys.maxLogDegree *
      ((sys.circuits.getD p.1 default).graph.lookups.size * wc) + B.messages * wmsg < char)
    (hsys : systemArityOk chans sys = true) (hprea : preambleArityOk chans pre = true)
    {fixed : Array (Array F)}
    (hfixed : fixedTableOk (sys.circuits.getD p.1 default) (lookupRecv cw (boolZeroCols (· == 1)
      (sys.circuits.getD p.1 default).graph) (sys.circuits.getD p.1 default) wc) fixed = true)
    (hn : 2 ^ hdr.logDegrees.getD p.2 0 ≤ fixed.size)
    (hrows : ∀ i < 2 ^ hdr.logDegrees.getD p.2 0,
      (colsPlainRow M sys hdr.logDegrees p (colsOfTuple (sys.circuits.getD p.1 default) 0
        (projTuple1 (sys.circuits.getD p.1 default) w)) i).preprocessed =
        (fixed.getD i #[]).map M.base.toModel) :
    ∃ zs : List (ℤ × List K),
      (zs.map fun it => ((it.1 : K), it.2)).Perm
        (itemsJ M sys pre hdr p (projTuple1 (sys.circuits.getD p.1 default) w)) ∧
      IntBalancedBy id zs ∧ sentMsgs zs = receivedMsgs zs := by
  obtain ⟨S, hS, htab⟩ := tableBalance_itemsJ_of_checks hpre hhdr hfail hbal hc hmsg hlt hsys
    hprea
  have hnodup := nodup_receivers_circuitMsgsT M.base hfixed _ hn hrows
  rw [← receiversOf_itemsJT M sys _ pre hdr p] at hnodup
  obtain ⟨hmap, hid, hsent⟩ := htab.sent_eq_received_of_nodup hnodup
  refine ⟨_, ?_, hid, hsent⟩
  rw [hmap, hS, ← map_snd_itemsJT M sys _ pre hdr p]
  exact perm_senders_append_receivers _

end Johnson

end CertiFri.Exec.Stark
