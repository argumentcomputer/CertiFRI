import CryptixProofs.CertiFRI.Exec.Stark.CompletenessPinned
import CryptixProofs.CertiFRI.Exec.Stark.HonestColumns

/-!
# Completeness of the pinned batch verifier for a satisfying witness

`verifyBatchPinned_complete`: for a key generated from the fixed traces `T` and a batch witness
whose zeros hold on its rows and whose lookup messages, with the claims and the messages of the
batch, are balanced, the pinned batch verifier accepts the batch proof of the honest prover with
the honest polynomials (`honestShardPolys`, `Exec/Stark/HonestColumns.lean`), unless one of the
failure events happens: a message has a vanishing lookup denominator at the run's `β`, `γ`
(`BatchDenominatorsOk` fails), or the out-of-domain point of a shard or the pinning point is bad
(`ShardPointsGood` fails).

## The statement the witness satisfies

* `ZerosHold` for every shard (`Exec/Stark/HonestColumns.lean`);
* `Balanced (honestBatchItems …)` (`Theory/Stark/Balance.lean`): the messages of the batch (with
  their multiplicities), the claims of every shard (multiplicity one) and the messages the rows of
  every active circuit send, grouped by fingerprint, have multiplicities adding up to zero in the
  field. Balance over the integers implies it.

`lookupSum_eq_zero_of_balanced`: the lookup sum of a balanced list is zero, whatever the
challenges. `messagesAccumulator_of_ne`: with nonzero denominators the verifier's accumulator
reports success and computes the lookup sum.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

/-! ## Balanced lists have a zero lookup sum -/

section Balance

variable {K : Type} [Field K]

open Classical in
/-- A sum over a list of a function of the fingerprint, times the multiplicity, regrouped by
fingerprint over a finite set containing every fingerprint. -/
theorem sum_mul_fp_eq_sum_filter (h : K[X] → K) (U : Finset K[X]) :
    ∀ items : List (K × List K), (∀ it ∈ items, fpPoly it.2 ∈ U) →
      (items.map fun it => it.1 * h (fpPoly it.2)).sum =
        ∑ f ∈ U, h f * ((items.filter fun it => fpPoly it.2 = f).map Prod.fst).sum
  | [], _ => by simp
  | it :: l, hU => by
    rw [List.map_cons, List.sum_cons,
      sum_mul_fp_eq_sum_filter h U l fun x hx => hU x (List.mem_cons_of_mem _ hx)]
    have hit := hU it List.mem_cons_self
    have hsplit : ∀ f ∈ U, h f * (((it :: l).filter fun x => fpPoly x.2 = f).map Prod.fst).sum =
        (if fpPoly it.2 = f then it.1 * h (fpPoly it.2) else 0) +
          h f * ((l.filter fun x => fpPoly x.2 = f).map Prod.fst).sum := by
      intro f _
      by_cases hf : fpPoly it.2 = f
      · simp only [List.filter_cons, hf, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
        ring
      · simp only [List.filter_cons, hf, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [hit, ↓reduceIte]

/-- **The lookup sum of a balanced list is zero**, at every pair of challenges. -/
theorem lookupSum_eq_zero_of_balanced {items : List (K × List K)} (hbal : Balanced items)
    (β γ : K) : lookupSum β γ items = 0 := by
  classical
  have h := sum_mul_fp_eq_sum_filter (fun f => (β + f.eval γ)⁻¹)
    (items.map fun it => fpPoly it.2).toFinset items
    (fun it hit => List.mem_toFinset.mpr (List.mem_map_of_mem hit))
  rw [lookupSum]
  have hl : (items.map fun it => it.1 / (β + (fpPoly it.2).eval γ)) =
      items.map fun it => it.1 * (fun f => (β + f.eval γ)⁻¹) (fpPoly it.2) :=
    List.map_congr_left fun it _ => div_eq_mul_inv _ _
  rw [hl, h]
  refine Finset.sum_eq_zero fun f _ => ?_
  have hb := hbal f
  convert mul_zero ((β + f.eval γ)⁻¹)

end Balance
/-! ## The verifier's accumulator with nonzero denominators -/

section Acc

variable {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K]
  (M : StarkModel F EF K)

/-- `messagesAccumulator_of_ne`, for the fold from `(true, a)`. -/
private theorem foldl_messages_of_ne (β γ : EF) (messages : List (Array F × F)) (a : EF)
    (h : ∀ msg ∈ messages, M.ext.toModel β
      + (fpPoly (msg.1.toList.map M.base.toModel)).eval (M.ext.toModel γ) ≠ 0) :
    (messages.foldl
        (fun (acc : Bool × EF) m =>
          (acc.1 && !(β + fingerprint γ m.1 == 0),
            acc.2 + (β + fingerprint γ m.1)⁻¹ * ExtensionOps.embed m.2)) (true, a)).1 = true ∧
      M.ext.toModel (messages.foldl
        (fun (acc : Bool × EF) m =>
          (acc.1 && !(β + fingerprint γ m.1 == 0),
            acc.2 + (β + fingerprint γ m.1)⁻¹ * ExtensionOps.embed m.2)) (true, a)).2 =
        M.ext.toModel a + lookupSum (M.ext.toModel β) (M.ext.toModel γ)
          (messages.map fun msg => (M.base.toModel msg.2, msg.1.toList.map M.base.toModel)) := by
  induction messages generalizing a with
  | nil => simp [lookupSum]
  | cons m l ih =>
    have hm := h m List.mem_cons_self
    have hb : (β + fingerprint γ m.1 == 0) = false := by
      cases hc : (β + fingerprint γ m.1 == 0)
      · rfl
      · refine absurd ((M.ext.beq_iff _ _).mp hc) ?_
        rw [M.ext.map_add, toModel_fingerprint, M.ext.map_zero]
        exact hm
    rw [List.foldl_cons, hb]
    simp only [Bool.not_false, Bool.and_true]
    obtain ⟨h1, h2⟩ := ih (a + (β + fingerprint γ m.1)⁻¹ * ExtensionOps.embed m.2)
      fun msg hmsg => h msg (List.mem_cons_of_mem _ hmsg)
    refine ⟨h1, ?_⟩
    rw [h2, M.ext.map_add, M.ext.map_mul, M.ext.map_inv, M.ext.map_add, toModel_fingerprint,
      M.embed, List.map_cons, lookupSum, lookupSum, List.map_cons, List.sum_cons, div_eq_mul_inv]
    ring

/-- **The verifier's accumulator with nonzero denominators** reports success and computes the
lookup sum of the messages. -/
theorem messagesAccumulator_of_ne (β γ : EF) (messages : List (Array F × F))
    (h : ∀ msg ∈ messages, M.ext.toModel β
      + (fpPoly (msg.1.toList.map M.base.toModel)).eval (M.ext.toModel γ) ≠ 0) :
    (messagesAccumulator β γ messages).1 = true ∧
      M.ext.toModel (messagesAccumulator β γ messages).2 =
        lookupSum (M.ext.toModel β) (M.ext.toModel γ)
          (messages.map fun msg => (M.base.toModel msg.2, msg.1.toList.map M.base.toModel)) := by
  have h' := foldl_messages_of_ne M β γ messages 0 h
  rw [M.ext.map_zero, zero_add] at h'
  exact h'

end Acc
/-! ## The messages of a batch -/

section Items

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- The messages of the batch, with their multiplicities, in the model. -/
def honestMsgItems (msgs : Array (BatchMessage F)) : List (K × List K) :=
  msgs.toList.map fun m => (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)

/-- The claims of a shard, each with multiplicity one, in the model. -/
def honestClaimItems (claims : Array (Array F)) : List (K × List K) :=
  claims.toList.map fun c => (M.base.toModel 1, c.toList.map M.base.toModel)

/-- The messages the rows of the active circuit at position `pos` send. -/
noncomputable def honestRowItems (w : ShardWitness F) (pos : ℕ) : List (K × List K) :=
  circuitItems M.base.toModel (circAt sys w pos)
    (fun r => pointRow (circAt sys w pos) (2 ^ w.logDegrees.getD pos 0)
      (M.gen (w.logDegrees.getD pos 0)) (baseCols M sys T w pos) #[]
      (M.gen (w.logDegrees.getD pos 0) ^ r)) (2 ^ w.logDegrees.getD pos 0)

/-- The messages of a shard: its claims and the messages of the rows of its active circuits. -/
noncomputable def honestShardItems (w : ShardWitness F) : List (K × List K) :=
  honestClaimItems M w.claims ++
    (List.range (activeIndices w.active).length).flatMap (honestRowItems M sys T w)

/-- **All the messages of a batch**: those of the batch, then those of every shard. -/
noncomputable def honestBatchItems (bw : BatchWitness F) : List (K × List K) :=
  honestMsgItems M bw.messages ++ (List.range bw.shards.size).flatMap fun h => honestShardItems M sys T (bw.shardAt h)

/-- **No message of the batch has a vanishing denominator** at `β`, `γ`. -/
def BatchDenominatorsOk (bw : BatchWitness F) (β γ : K) : Prop :=
  ∀ it ∈ honestBatchItems M sys T bw, β + (fpPoly it.2).eval γ ≠ 0

/-- The lookup sum over a `flatMap` on a range. -/
theorem lookupSum_flatMap_range' (β γ : K) (f : ℕ → List (K × List K)) (n : ℕ) :
    lookupSum β γ ((List.range n).flatMap f) = ∑ i ∈ Finset.range n, lookupSum β γ (f i) := by
  induction n with
  | zero => simp [lookupSum]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, lookupSum_append, ih, Finset.sum_range_succ,
      List.flatMap_singleton]

/-- The lookup sum leaving position `p` is the one entering it plus the lookup sum of the
messages of its rows. -/
theorem accChain_succ (w : ShardWitness F) (β γ acc : K) (p : ℕ)
    (hplain : (circAt sys w p).LookupsPlain) :
    accChain M sys T w β γ acc (p + 1) =
      accChain M sys T w β γ acc p + lookupSum β γ (honestRowItems M sys T w p) := by
  have h := honestNext_sub M.base.toModel (c := circAt sys w p) hplain
    (2 ^ w.logDegrees.getD p 0) (M.gen (w.logDegrees.getD p 0))
    (cols := baseCols M sys T w p) (cols' := baseCols M sys T w p) rfl rfl #[] β γ
    (accChain M sys T w β γ acc p)
  rw [sub_eq_iff_eq_add'] at h
  exact h

/-- The lookup sum leaving the first `n` positions. -/
theorem accChain_eq (w : ShardWitness F) (β γ acc : K) (n : ℕ)
    (hplain : ∀ p < n, (circAt sys w p).LookupsPlain) :
    accChain M sys T w β γ acc n =
      acc + lookupSum β γ ((List.range n).flatMap (honestRowItems M sys T w)) := by
  induction n with
  | zero => simp [accChain, lookupSum]
  | succ n ih =>
    rw [accChain_succ M sys T w β γ acc n (hplain n (Nat.lt_succ_self n)),
      ih fun p hp => hplain p (Nat.lt_succ_of_lt hp), List.range_succ, List.flatMap_append,
      lookupSum_append, List.flatMap_singleton, add_assoc]

end Items

/-! ## The theorem -/

section Main

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

omit [DecidableEq K] in
/-- The message of a lookup on a row is `β` plus the fingerprint of its argument values. -/
theorem messageVal_eq_eval (β γ : K) (buf : Array K) (l : Lookup) :
    messageVal β γ buf l = β + (fpPoly (l.args.toList.map fun a => buf.getD a 0)).eval γ := by
  rw [messageVal, eval_fpPoly_eq_sum, List.length_map, Array.length_toList]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem hi', Option.map_some, Option.getD_some,
    Array.getD_eq_getD_getElem? (xs := l.args), Array.getElem?_eq_getElem hi', Option.getD_some]

omit [FieldOps F] [TwoAdicOps F] in
/-- An active circuit is a circuit of the system. -/
theorem lt_of_mem_activeIndices {active : Array Bool} {ci : ℕ} (h : ci ∈ activeIndices active) :
    ci < active.size :=
  List.mem_range.mp (List.mem_filter.mp h).1

omit [FieldOps F] [TwoAdicOps F] in
/-- The circuit of an active circuit index is a member of the system's circuits. -/
theorem getD_mem_circuits {ci : ℕ} (h : ci < sys.circuits.size) :
    sys.circuits.getD ci default ∈ sys.circuits.toList := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
  exact Array.getElem_mem_toList h

/-- **Completeness of the pinned batch verifier for a satisfying witness.**

Let the key be generated from the fixed traces `T` (`fixedTraceOk`, and its commitment is that of
the input scheme to their low-degree extensions, `hcommit`), with positions under the commitment
that are ranks (`rankOk`), no fixed width without a fixed trace (`FixedOk`), zeros and lookups
that read neither the lookup trace nor the public values, one extension element per lookup group,
and supported sizes within the two-adicity. Let the batch witness have a shard, every shard pass
the shape checks (`shardWitnessOk`, `pcsShapeOk`) and the degree check (`quotientFitsOk`), its
zeros hold on its rows (`ZerosHold`), and all the messages of the batch be balanced
(`Balanced (honestBatchItems …)`). Let the opening prover be complete and the extension's coordinates
independent over the base field. Then the pinned batch verifier accepts the batch proof of the
honest prover, unless a failure event happens at the challenges of the run: a vanishing lookup
denominator at `β`, `γ` (`BatchDenominatorsOk`), or a bad out-of-domain point of some shard or a
bad pinning point (`ShardPointsGood`). -/
theorem verifyBatchPinned_complete [BEq D] [LawfulBEq D] [Inhabited D]
    (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
    (prover : PcsProver M commitIn (pinnedPcsCheck multiArity inputMmcs friMmcs chal))
    (hinj : Function.Injective M.ext.toModel) (hindep : M.extData.IndepOver (baseField M))
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * M.extData.d)
    (bw : BatchWitness F) (init : σ) (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOk sys (ExtensionOps.degree (F := F) (EF := EF)) (bw.shardAt h) = true)
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold M sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems M sys T bw))
    (hden : BatchDenominatorsOk M sys T bw
      (M.ext.toModel (honestLookup M sys T commitIn chal bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init).1)
      (M.ext.toModel (honestLookup M sys T commitIn chal bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init).2.1))
    (hgood : ∀ h < bw.shards.size, ShardPointsGood M sys (bw.shardAt h)
      (M.ext.toModel (honestZeta M sys T commitIn chal prover.prove bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init h))
      (M.ext.toModel (honestZ0 M sys commitIn chal bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init).1))
    (hopen : ∀ h < bw.shards.size, ShardPre M sys T commitIn chal prover (bw.shardAt h)
      (honestShardPolys M sys T (bw.shardAt h))
      (honestLookup M sys T commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).2.2
      (honestLookup M sys T commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).1
      (honestLookup M sys T commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).2.1
      (honestZ0 M sys commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).1 h :=
      by intros; trivial) :
    verifyBatchPinned multiArity inputMmcs friMmcs chal init sys
      (honestPinnedBatch M sys T commitIn chal prover.prove bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init) = true := by
  set P : ℕ → ShardPolys K := fun h => honestShardPolys M sys T (bw.shardAt h) with hP
  set lk := honestLookup M sys T commitIn chal bw P init with hlk
  -- Facts about active circuits.
  have hci : ∀ h < bw.shards.size, ∀ ci ∈ activeIndices (bw.shardAt h).active,
      ci < sys.circuits.size := by
    intro h hh ci hmem
    have := lt_of_mem_activeIndices hmem
    have hsz := hw h hh
    simp only [shardWitnessOk, Bool.and_eq_true, beq_iff_eq] at hsz
    rw [← hsz.1.1.1]
    exact this
  have hcircAt : ∀ h < bw.shards.size, ∀ p < (activeIndices (bw.shardAt h).active).length,
      circAt sys (bw.shardAt h) p ∈ sys.circuits.toList := by
    intro h hh p hp
    refine getD_mem_circuits sys (hci h hh _ ?_)
    rw [circuitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    exact List.getElem_mem hp
  -- Membership of the items.
  have hmemMsg : ∀ it ∈ honestMsgItems M bw.messages, it ∈ honestBatchItems M sys T bw :=
    fun it hit => List.mem_append_left _ hit
  have hmemShard : ∀ h < bw.shards.size, ∀ it ∈ honestShardItems M sys T (bw.shardAt h),
      it ∈ honestBatchItems M sys T bw := fun h hh it hit =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh, hit⟩)
  have hmemClaim : ∀ h < bw.shards.size, ∀ it ∈ honestClaimItems M (bw.shardAt h).claims,
      it ∈ honestBatchItems M sys T bw := fun h hh it hit => hmemShard h hh it (List.mem_append_left _ hit)
  have hmemRow : ∀ h < bw.shards.size, ∀ p < (activeIndices (bw.shardAt h).active).length,
      ∀ it ∈ honestRowItems M sys T (bw.shardAt h) p, it ∈ honestBatchItems M sys T bw :=
    fun h hh p hp it hit => hmemShard h hh it
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, hit⟩))
  -- The accumulators of the verifier.
  have hmsgAcc := messagesAccumulator_of_ne M lk.1 lk.2.1
    (bw.messages.toList.map fun m => (m.args, m.multiplicity)) (fun msg hmsg => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hmsg
      exact hden _ (hmemMsg _ (List.mem_map.mpr ⟨m, hm, rfl⟩)))
  have hclAcc : ∀ h < bw.shards.size, _ := fun h hh => messagesAccumulator_of_ne M lk.1 lk.2.1
    ((bw.shardAt h).claims.toList.map fun claim => (claim, (1 : F))) (fun msg hmsg => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmsg
      exact hden _ (hmemClaim h hh _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
  refine verifyBatchPinned_honest M sys T multiArity inputMmcs friMmcs chal commitIn prover hinj
    hfixed hrank hT hcommit bw P init hS hw hpcs hmsgAcc.1 (fun h hh => (hclAcc h hh).1)
    (fun h hh => honestShardPolys_honest M sys T (bw.shardAt h) hindep hT (hw h hh) htwo
      (fun p hp => hplain _ (getD_mem_circuits sys (hci h hh _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)))))
      (fun p hp => hwidth _ (getD_mem_circuits sys (hci h hh _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)))))
      (hfit h hh) (hzeros h hh) _ _ _ ?_) hgood ?_ hopen
  · -- no message of a row has a vanishing denominator
    intro p hp r hr l hl
    obtain ⟨ci, pos⟩ := p
    dsimp only at hp hr hl ⊢
    have hget := List.mem_zipIdx_iff_getElem?.mp hp
    have hpos : pos < (activeIndices (bw.shardAt h).active).length :=
      (List.getElem?_eq_some_iff.mp hget).1
    have hcircAt' : circAt sys (bw.shardAt h) pos = sys.circuits.getD ci default := by
      rw [circAt, circuitAt_of_mem hp]
    have hitem : ((rowBuf M.base.toModel (sys.circuits.getD ci default)
          (2 ^ (bw.shardAt h).logDegrees.getD pos 0) (M.gen ((bw.shardAt h).logDegrees.getD pos 0))
          (baseCols M sys T (bw.shardAt h) pos) r).getD l.multiplicity 0,
        l.args.toList.map fun a => (rowBuf M.base.toModel (sys.circuits.getD ci default)
          (2 ^ (bw.shardAt h).logDegrees.getD pos 0) (M.gen ((bw.shardAt h).logDegrees.getD pos 0))
          (baseCols M sys T (bw.shardAt h) pos) r).getD a 0) ∈
        honestRowItems M sys T (bw.shardAt h) pos := by
      rw [honestRowItems, circuitItems, hcircAt']
      exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr,
        List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩⟩
    rw [messageVal_eq_eval]
    exact hden _ (hmemRow h hh pos hpos _ hitem)
  · -- the balance
    have hm : ((bw.messages.toList.map fun m => (m.args, m.multiplicity)).map fun msg =>
        (M.base.toModel msg.2, msg.1.toList.map M.base.toModel)) = honestMsgItems M bw.messages := by
      rw [List.map_map]; rfl
    have hterm : ∀ h ∈ Finset.range bw.shards.size,
        (P h).accOut (M.ext.toModel lk.1) (M.ext.toModel lk.2.1)
          (M.ext.toModel (claimsAccumulator lk.1 lk.2.1 (bw.shardAt h).claims).2)
          ((activeIndices (bw.shardAt h).active).length - 1) =
        lookupSum (M.ext.toModel lk.1) (M.ext.toModel lk.2.1)
          (honestShardItems M sys T (bw.shardAt h)) := by
      intro h hh
      have hh' := Finset.mem_range.mp hh
      have hpos : 0 < (activeIndices (bw.shardAt h).active).length := by
        have hsz := hw h hh'
        simp only [shardWitnessOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
          at hsz
        exact List.length_pos_of_ne_nil hsz.1.1.2
      show accChain M sys T (bw.shardAt h) _ _ _
          ((activeIndices (bw.shardAt h).active).length - 1 + 1) = _
      rw [Nat.sub_add_cancel hpos, accChain_eq M sys T _ _ _ _ _
        (fun p hp => (hplain _ (hcircAt h hh' p hp)).1),
        show claimsAccumulator lk.1 lk.2.1 (bw.shardAt h).claims = messagesAccumulator lk.1 lk.2.1
          ((bw.shardAt h).claims.toList.map fun claim => (claim, (1 : F))) from rfl, (hclAcc h hh').2,
        honestShardItems,
        lookupSum_append]
      congr 2
      rw [List.map_map]; rfl
    rw [hmsgAcc.2, hm, Finset.sum_congr rfl hterm, ← lookupSum_flatMap_range', ← lookupSum_append]
    exact lookupSum_eq_zero_of_balanced hbal _ _

end Main

end Cryptix.CertiFRI.Exec.Stark
