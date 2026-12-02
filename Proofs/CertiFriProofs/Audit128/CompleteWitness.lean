import CertiFriProofs.P3.CompleteFinalProfiles
import CertiFriProofs.P3.WireRoundTrip

/-!
# A non-degenerate witness meeting every hypothesis of the final completeness theorem

`verifyBytesPinned_complete_final` (`P3/CompleteFinal.lean`) takes `Bool` checks on the key, the
profile, the fixed traces and the witness, the statement of a satisfying witness (`ZerosHold` on
every shard, `Balanced` lookup messages) and the commitment of the key to the fixed traces under
the Merkle oracle `GM`. This file exhibits one system and one batch witness that meet all of them
at once, with a fixed table, a lookup into it and a non-empty main trace.

## The system

One circuit (`circ`), pinned, at `FriParams.v6Binary` (`v6PinnedProfile bounds false`):

* a fixed trace of one column and two rows, the table `t = (5, 7)`;
* a main trace of one column `x`;
* the nodes `x, t, 1, -1, t_next, x - t_next`; the zero `x - t_next` (each row of `x` is the
  next row of the table, cyclically);
* two lookups: `x` with multiplicity `1` and `t` with multiplicity `-1`, so the values of `x`
  must be a permutation of the table.

The witness has one shard activating the circuit at height `2` (`logDegrees = #[1]`) with main
trace `x = (7, 5)`, no claims, and no batch messages. The four lookup messages of its rows are
`(1, [7]), (-1, [5]), (1, [5]), (-1, [7])`.

## The key

For a digest `d`, `keyOf d` is the key of the circuit with preprocessed commitment the single
root `d`; its system is `sysOf d`. The key generated under an oracle `GM` is `keyOf (rootOf GM)`,
with `rootOf GM` the Merkle root under `GM` of the low-degree extension of the table: the
commitment hypothesis of the theorem then holds by construction, for every `GM`. No check on the
key or the system reads `d` itself (at most whether there is a commitment), so each holds for
every `d` once it holds for one; the checks are
evaluated by kernel reduction, including the BLAKE3 digest of the circuit in `Key.check`.

## Main results

* `zerosHold`: the zero of the circuit vanishes on both rows of the witness, with the columns
  read through their interpolants.
* `balanced`: the lookup messages of the batch are balanced.
* `checks`: every hypothesis but the commitment, for the key `keyOf d` of every `d`;
  `commit_rootOf`: the commitment of `keyOf (rootOf GM)` is the Merkle root of the table under
  `GM`.
* `hypotheses`: every hypothesis of `verifyBytesPinned_complete_final` at `keyOf (rootOf GM)`,
  `sysOf (rootOf GM)`, the table, the witness and `W = 1`, for every `GM`.
* `complete`: the conclusion of `verifyBytesPinned_complete_final` on this witness, for every
  `GM`.

The instance shows that the hypotheses can hold together, not a useful success probability: with
`W = 1` candidate for each proof-of-work witness at `queryPowBits = 20`, the bound on the
probability of failure the theorem gives is close to `1`. Its profile is `v6PinnedProfile`.
-/

namespace CertiFri.Audit128.CompleteWitness

open CertiFri CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Exec CertiFri.Exec.Stark
  CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.ByteOracle CertiFri.P3.Complete CertiFri.P3.HonestWire
  CertiFri.P3.HonestChecks CertiFri.P3.HonestRunPow CertiFri.P3.HonestRunBound
  CertiFri.P3.CompleteFinal CertiFri.P3.GoldilocksExt3 CertiFri.Oracle CertiFri.Oracle.OracleComp
  Encoding HonestRunOracle OracleSplit HonestRunC PowSearch PowProgram

/-! ## The system and the witness -/

/-- The circuit: main column `x`, fixed column `t` of two rows, the zero `x - t_next`, and the
lookups `(1, [x])` and `(-1, [t])`. -/
def circ : KeyCircuit where
  mainWidth := 1
  preprocessedWidth := 1
  preprocessedHeight := 2
  maxConstraintDegree := 2
  lookupGroupSize := 1
  lookupPrefixLen := 4
  graph :=
    { nodes := #[.var ⟨.main, false, 0⟩, .var ⟨.preprocessed, false, 0⟩, .const 1, .neg 2,
        .var ⟨.preprocessed, true, 0⟩, .sub 0 4]
      zeros := #[5]
      lookups := #[⟨2, #[0]⟩, ⟨3, #[1]⟩] }

/-- The parameters of `FriParams.v6Binary`, cap height `0`, with stage-1 pinning. -/
def params : KeyParams := ⟨2, 0, 0, 1, 128, 0, 20, true⟩

/-- The key of the circuit with preprocessed commitment the single root `d`. -/
def keyOf (d : Digest) : Key where
  vkDigest := vkDigestOf #[circ] #[1]
  params := params
  circuits := #[circ]
  preprocessedCommit := some #[d]
  preprocessedIndices := #[some 0]

/-- The system of the circuit, without commitment. -/
def sys0 : System Goldilocks Digest :=
  { circuits := #[circ.toCircuit], preprocessedCommit := none,
    preprocessedIndices := #[some 0], fri := params.toFriParams,
    maxLogDegree := twoAdicity - params.logBlowup }

/-- The system of `keyOf d`. -/
def sysOf (d : Digest) : System Goldilocks Digest := { sys0 with preprocessedCommit := some d }

/-- The fixed trace: the table `(5, 7)`. -/
def table : FixedTrace Goldilocks := #[#[#[Goldilocks.ofNat 5], #[Goldilocks.ofNat 7]]]

/-- The main column `x = (7, 5)`. -/
def xs : Array Goldilocks := #[Goldilocks.ofNat 7, Goldilocks.ofNat 5]

/-- The shard: the circuit active at height `2`, main trace `xs`, no claims. -/
def shard : ShardWitness Goldilocks := ⟨#[true], #[1], fun _ r => #[xs.getD r 0], #[]⟩

/-- The batch witness: one shard, no messages. -/
def bw : BatchWitness Goldilocks := ⟨#[shard], #[]⟩

/-- Size bounds that the witness meets: one shard, `2` rows, `4` lookup messages. -/
def bounds : BatchBounds := ⟨1, 0, 0, 0, 2, 4⟩

/-- The binary pinned profile at `bounds`. -/
def P : Profile := v6PinnedProfile bounds false

/-- The Merkle root of the fixed traces under `GM`: the commitment key generation writes. -/
noncomputable def rootOf (GM : DomainSep.KeyedInput → Digest) : Digest :=
  Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys0 table)

theorem toPinnedSystem_keyOf (d : Digest) : (keyOf d).toPinnedSystem = some (sysOf d) := by
  simp [Key.toPinnedSystem, Key.buildSystem, keyOf, sysOf, sys0, params]

/-! ## The rows of the witness -/

/-- The values of row `r` of the circuit, as `ZerosHold` and the lookup messages read them. -/
noncomputable def row (d : Digest) (r : ℕ) : RowValues Fp3Model :=
  pointRow circ.toCircuit 2 (starkModel.gen 1) (baseCols starkModel (sysOf d) table shard 0) #[]
    (starkModel.gen 1 ^ r)

theorem twoAdicity_ge : (1 : ℕ) ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by decide

theorem gen_sq : (starkModel.gen 1 : Fp3Model) ^ 2 = 1 :=
  (starkModel.generator 1 twoAdicity_ge).pow_eq_one

theorem fixedLog_table : fixedLog table 0 = 1 := by decide +kernel

theorem varVal_main (d : Digest) {r : ℕ} (hr : r < 2) :
    varVal (row d r) ⟨.main, false, 0⟩ = starkModel.base.toModel (xs.getD r 0) := by
  have h := eval_traceInterp starkModel twoAdicity_ge
    (fun r => starkModel.base.toModel ((shard.main 0 r).getD 0 0)) (r := r) hr
  simp only [varVal, row, pointRow, baseCols, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simpa [mainInterp, shard, circ, KeyCircuit.toCircuit] using h

theorem fixedCol_table (d : Digest) :
    fixedCol starkModel (sysOf d) table (circuitAt shard.active 0) 0 =
      fixedInterp starkModel table 0 0 := by
  simp [fixedCol, circuitAt, activeIndices, shard, sysOf, sys0]

theorem eval_fixed {r : ℕ} (hr : r < 2) :
    (fixedInterp starkModel table 0 0).eval (starkModel.gen 1 ^ r) =
      fixedVal starkModel table 0 r 0 := by
  unfold fixedInterp
  rw [fixedLog_table]
  exact Lagrange.eval_interpolate_at_node _
    (fun a ha b hb hab => (starkModel.generator 1 twoAdicity_ge).pow_inj
      (Finset.mem_coe.mp ha |> Finset.mem_range.mp)
      (Finset.mem_coe.mp hb |> Finset.mem_range.mp) hab)
    (Finset.mem_range.mpr hr)

theorem varVal_pre (d : Digest) {r : ℕ} (hr : r < 2) :
    varVal (row d r) ⟨.preprocessed, false, 0⟩ = fixedVal starkModel table 0 r 0 := by
  simp only [varVal, row, pointRow, baseCols, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simpa [fixedCol_table, circ, KeyCircuit.toCircuit] using eval_fixed hr

theorem varVal_preNext (d : Digest) {r : ℕ} (hr : r < 2) :
    varVal (row d r) ⟨.preprocessed, true, 0⟩ = fixedVal starkModel table 0 ((r + 1) % 2) 0 := by
  simp only [varVal, row, pointRow, baseCols, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  have hx : starkModel.gen 1 ^ r * starkModel.gen 1 = starkModel.gen 1 ^ ((r + 1) % 2) := by
    interval_cases r
    · simp
    · rw [← pow_succ, gen_sq]; simp
  simpa [fixedCol_table, hx, circ, KeyCircuit.toCircuit] using
    eval_fixed (Nat.mod_lt (r + 1) (by decide))

theorem sweep_zero (v : RowValues Fp3Model) :
    (sweep starkModel.base.toModel circ.graph.nodes v).getD 5 0 =
      varVal v ⟨.main, false, 0⟩ - varVal v ⟨.preprocessed, true, 0⟩ := rfl

/-! ## The statement holds -/

/-- **The zero `x - t_next` vanishes on both rows of the witness.** -/
theorem zerosHold (d : Digest) : ZerosHold starkModel (sysOf d) table shard := by
  intro p hp r hr z hz
  simp [activeIndices, shard] at hp
  subst hp
  simp [sysOf, sys0, circ, KeyCircuit.toCircuit] at hz
  subst hz
  have hr' : r < 2 := by simp [shard] at hr; omega
  change (sweep starkModel.base.toModel circ.graph.nodes (row d r)).getD 5 0 = 0
  rw [sweep_zero, varVal_main d hr', varVal_preNext d hr']
  interval_cases r <;> simp [xs, fixedVal, fixedRows, table]

/-- Two messages, each sent once and taken back once, are balanced. -/
theorem balanced_swap {K : Type} [Field K] (m a b : K) :
    Balanced [(m, [a]), (-m, [b]), (m, [b]), (-m, [a])] := by
  intro p
  by_cases ha : fpPoly [a] = p <;> by_cases hb : fpPoly [b] = p <;> simp [List.filter, ha, hb]

/-- The lookup messages of the batch: `(1, [x_r])` and `(-1, [t_r])` for both rows. -/
theorem honestBatchItems_eq (d : Digest) :
    honestBatchItems starkModel (sysOf d) table bw =
      [(starkModel.base.toModel 1, [varVal (row d 0) ⟨.main, false, 0⟩]),
        (-starkModel.base.toModel 1, [varVal (row d 0) ⟨.preprocessed, false, 0⟩]),
        (starkModel.base.toModel 1, [varVal (row d 1) ⟨.main, false, 0⟩]),
        (-starkModel.base.toModel 1, [varVal (row d 1) ⟨.preprocessed, false, 0⟩])] := rfl

/-- **The lookup messages of the batch are balanced.** -/
theorem balanced (d : Digest) : Balanced (honestBatchItems starkModel (sysOf d) table bw) := by
  rw [honestBatchItems_eq, varVal_main d (r := 0) (by decide), varVal_main d (r := 1) (by decide),
    varVal_pre d (r := 0) (by decide), varVal_pre d (r := 1) (by decide)]
  have h0 : starkModel.base.toModel (xs.getD 0 0) = fixedVal starkModel table 0 1 0 := rfl
  have h1 : starkModel.base.toModel (xs.getD 1 0) = fixedVal starkModel table 0 0 0 := rfl
  rw [h0, h1]
  exact balanced_swap _ _ _

/-! ## The checks -/

theorem decodeKey_keyOf (d : Digest) : decodeKey (encodeKey (keyOf d)) = some (keyOf d) :=
  decodeKey_encodeKey _
    (Key.wireOk_spec (by show (keyOf default).wireOk = true; decide +kernel))
    (by show (keyOf default).check = true; decide +kernel)

theorem fixedCircuits_sysOf (d : Digest) : fixedCircuits (sysOf d) = [0] := rfl

theorem allPcsShapeOk_commit (s : System Goldilocks Digest) (d d' : Digest)
    (bw : BatchWitness Goldilocks) :
    allPcsShapeOk { s with preprocessedCommit := some d } bw =
      allPcsShapeOk { s with preprocessedCommit := some d' } bw := rfl

theorem fixedMatsF_sysOf (d : Digest) :
    fixedMatsF starkModel (sysOf d) table = fixedMatsF starkModel sys0 table := rfl

/-- **The key generated under `GM` commits to the fixed traces**: its commitment is their Merkle
root under `GM`. -/
theorem commit_rootOf (GM : DomainSep.KeyedInput → Digest) :
    (sysOf (rootOf GM)).preprocessedCommit = (if fixedCircuits (sysOf (rootOf GM)) = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM)
        (fixedMatsF starkModel (sysOf (rootOf GM)) table))) := by
  rw [fixedCircuits_sysOf, ite_eq_right_of_eq_false _ _ (eq_false (List.cons_ne_nil _ _)),
    fixedMatsF_sysOf]
  rfl

/-- **Every hypothesis of `verifyBytesPinned_complete_final` but the commitment**, at the key
`keyOf d`, its system, the table, the witness and `W = 1`, for every commitment `d`. -/
theorem checks (d : Digest) :
    decodeKey (encodeKey (keyOf d)) = some (keyOf d) ∧
      (keyOf d).toPinnedSystem = some (sysOf d) ∧
      decide ((sysOf d).fri = P.fri) = true ∧ P.zk = false ∧ P.stage1Pinning = true ∧
      Stark.Admissible.fixedOk (sysOf d) = true ∧ rankOk (sysOf d) = true ∧
      Stark.Admissible.lookupsPlainOk (sysOf d) = true ∧
      Stark.Admissible.constraintsPlainOk (sysOf d) = true ∧
      stage2WidthOk 3 (sysOf d) = true ∧
      fixedTraceOk (sysOf d) table = true ∧
      (bw.shards.size != 0) = true ∧
      allShardsOk (sysOf d) bw = true ∧ allPcsShapeOk (sysOf d) bw = true ∧
      shardCountOk bw = true ∧ messagesWireOkB bw.messages = true ∧
      witnessPinnedPreambleChecks P (sysOf d) bw = true ∧
      P.statementAdmitted (sysOf d) (witnessClaims bw) bw.messages = true ∧
      honestWireOk (sysOf d) bw = true ∧ claimsWireOkB (witnessClaims bw) = true ∧
      (∀ h < bw.shards.size, ZerosHold starkModel (sysOf d) table (bw.shardAt h)) ∧
      Balanced (honestBatchItems starkModel (sysOf d) table bw) ∧
      1 ≤ 1 ∧ 1 ≤ Goldilocks.order := by
  refine ⟨decodeKey_keyOf d, toPinnedSystem_keyOf d, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, balanced d, le_rfl, by decide⟩
  · show decide (sys0.fri = P.fri) = true; decide +kernel
  · show Stark.Admissible.fixedOk sys0 = true; decide +kernel
  · show rankOk sys0 = true; decide +kernel
  · show Stark.Admissible.lookupsPlainOk sys0 = true; decide +kernel
  · show Stark.Admissible.constraintsPlainOk sys0 = true; decide +kernel
  · show stage2WidthOk 3 sys0 = true; decide +kernel
  · show fixedTraceOk sys0 table = true; decide +kernel
  · show allShardsOk sys0 bw = true; decide +kernel
  · exact (allPcsShapeOk_commit sys0 d default bw).trans (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · show witnessPinnedPreambleChecks P sys0 bw = true; decide +kernel
  · show P.statementAdmitted sys0 (witnessClaims bw) bw.messages = true; decide +kernel
  · show honestWireOk sys0 bw = true; decide +kernel
  · decide +kernel
  · intro h hh
    obtain rfl : h = 0 := by simpa [bw] using hh
    exact zerosHold d

/-- **Every hypothesis of `verifyBytesPinned_complete_final`** at the key generated under `GM`,
its system, the table, the witness and `W = 1`. -/
theorem hypotheses (GM : DomainSep.KeyedInput → Digest) :
    let d := rootOf GM
    decodeKey (encodeKey (keyOf d)) = some (keyOf d) ∧
      (keyOf d).toPinnedSystem = some (sysOf d) ∧
      decide ((sysOf d).fri = P.fri) = true ∧ P.zk = false ∧ P.stage1Pinning = true ∧
      Stark.Admissible.fixedOk (sysOf d) = true ∧ rankOk (sysOf d) = true ∧
      Stark.Admissible.lookupsPlainOk (sysOf d) = true ∧
      Stark.Admissible.constraintsPlainOk (sysOf d) = true ∧
      stage2WidthOk 3 (sysOf d) = true ∧
      fixedTraceOk (sysOf d) table = true ∧
      (bw.shards.size != 0) = true ∧
      allShardsOk (sysOf d) bw = true ∧ allPcsShapeOk (sysOf d) bw = true ∧
      shardCountOk bw = true ∧ messagesWireOkB bw.messages = true ∧
      witnessPinnedPreambleChecks P (sysOf d) bw = true ∧
      P.statementAdmitted (sysOf d) (witnessClaims bw) bw.messages = true ∧
      honestWireOk (sysOf d) bw = true ∧ claimsWireOkB (witnessClaims bw) = true ∧
      (∀ h < bw.shards.size, ZerosHold starkModel (sysOf d) table (bw.shardAt h)) ∧
      Balanced (honestBatchItems starkModel (sysOf d) table bw) ∧
      1 ≤ 1 ∧ 1 ≤ Goldilocks.order ∧
      (sysOf d).preprocessedCommit = (if fixedCircuits (sysOf d) = [] then none
        else some (Merkle.root (baseHasherOf .v6Batch GM)
          (fixedMatsF starkModel (sysOf d) table))) :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24⟩ := checks (rootOf GM)
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22, h23, h24, commit_rootOf GM⟩

/-- **The final completeness theorem on the witness**, for every Merkle oracle `GM`: with the key
generated under `GM` and the search over one candidate, the honest run fails with probability at
most `idealPinned + powCost + collisionBound`, and on every transcript oracle on which it succeeds
the pinned byte-level verifier accepts the honest proof. -/
theorem complete (GM : DomainSep.KeyedInput → Digest) :
    let d := rootOf GM
    (honestRunPowC (sysOf d) table (keyOf d) bw P (candsOf 1) GM).QueryBound
        (runQueries bw.shards.size + powQueries (sysOf d) bw 1 P.multiArity) ∧
      prob (fun b _ => b = false) (honestRunPowC (sysOf d) table (keyOf d) bw P (candsOf 1) GM)
          [] ≤
        idealPinned (sysOf d) table bw + powCost (sysOf d) bw 1 P.multiArity +
          collisionBound (runQueries bw.shards.size + powQueries (sysOf d) bw 1 P.multiArity) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowC (sysOf d) table (keyOf d) bw P (candsOf 1) GM).run GT = true →
        P.verifyBytesPinnedOf (mix GM GT) (encodeKey (keyOf d))
          (encodeClaims (witnessClaims bw)) (encodeMessages bw.messages)
          (encodeBatchPinned (honestBytesBatch P (mix GM GT) (keyOf d) (sysOf d) table bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf 1) 0 s b))) =
            true := by
  intro d
  obtain ⟨hk, hs, hfri, hzk, hpin, hfixed, hrank, hplainL, hplainZ, hwidth, hT, hS, hw, hpcs,
    hcount, hmw, hpre, hadm, hwire, hcw, hzeros, hbal, hW1, hW, hcommit⟩ := hypotheses GM
  exact verifyBytesPinned_complete_final P hk hs hfri hzk hpin hfixed hrank hplainL hplainZ hwidth
    table hT bw hS hw hpcs hcount hmw hpre hadm hwire hcw hzeros hbal 1 hW1 hW GM hcommit

end CertiFri.Audit128.CompleteWitness
