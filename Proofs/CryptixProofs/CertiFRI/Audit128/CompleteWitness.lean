import CryptixProofs.CertiFRI.P3.CompleteFinalProfiles
import CryptixProofs.CertiFRI.P3.WireRoundTrip
import CryptixProofs.CertiFRI.P3.PowFailBound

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
  `GM`, with one candidate per search (`W = 1`); `complete_of`: the same for every `1 ≤ W ≤ p`.
* `complete_budget`: with `W = 2 ^ 30` candidates per search, the honest run fails with
  probability at most `2 ^ -128`, for every `GM`. The terms of the bound are evaluated on the
  instance: the proof-of-work term is at most `2 ^ -1024` (`powFail_two_pow_le`), the ideal term
  at most `1000 / 2 ^ 189`, the rejection terms at most `3015 / 2 ^ 200`, the collision term at
  most `2 ^ 80 / 2 ^ 256`.

With `W = 1` the bound on the probability of failure is close to `1`: one candidate passes a
search at `queryPowBits = 20` with probability `2 ^ -20`. The profile is `v6PinnedProfile`.
-/

namespace Cryptix.CertiFRI.Audit128.CompleteWitness

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.P3.HonestWire
  Cryptix.CertiFRI.P3.HonestChecks Cryptix.CertiFRI.P3.HonestRunPow Cryptix.CertiFRI.P3.HonestRunBound
  Cryptix.CertiFRI.P3.CompleteFinal Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Encoding HonestRunOracle OracleSplit HonestRunC PowSearch PowProgram HonestRunIdeal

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

/-! ## Any number of candidates

No hypothesis but `1 ≤ W ≤ p` reads the number `W` of candidates of the witness search, so the
instance meets the hypotheses for every such `W`. -/

/-- **The final completeness theorem on the witness, with `W` candidates per search**, for every
`1 ≤ W ≤ p` and every Merkle oracle `GM`. -/
theorem complete_of (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest) :
    let d := rootOf GM
    (honestRunPowC (sysOf d) table (keyOf d) bw P (candsOf W) GM).QueryBound
        (runQueries bw.shards.size + powQueries (sysOf d) bw W P.multiArity) ∧
      prob (fun b _ => b = false) (honestRunPowC (sysOf d) table (keyOf d) bw P (candsOf W) GM)
          [] ≤
        idealPinned (sysOf d) table bw + powCost (sysOf d) bw W P.multiArity +
          collisionBound (runQueries bw.shards.size + powQueries (sysOf d) bw W P.multiArity) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowC (sysOf d) table (keyOf d) bw P (candsOf W) GM).run GT = true →
        P.verifyBytesPinnedOf (mix GM GT) (encodeKey (keyOf d))
          (encodeClaims (witnessClaims bw)) (encodeMessages bw.messages)
          (encodeBatchPinned (honestBytesBatch P (mix GM GT) (keyOf d) (sysOf d) table bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  intro d
  obtain ⟨hk, hs, hfri, hzk, hpin, hfixed, hrank, hplainL, hplainZ, hwidth, hT, hS, hw, hpcs,
    hcount, hmw, hpre, hadm, hwire, hcw, hzeros, hbal, -, -, hcommit⟩ := hypotheses GM
  exact verifyBytesPinned_complete_final P hk hs hfri hzk hpin hfixed hrank hplainL hplainZ hwidth
    table hT bw hS hw hpcs hcount hmw hpre hadm hwire hcw hzeros hbal W hW1 hW GM hcommit

/-! ## A search over `2 ^ 30` candidates

At `queryPowBits = 20` a search over `2 ^ 30 = 2 ^ (20 + 10)` candidates fails with probability at
most `2 ^ -1024` (`powFail_two_pow_le`). The other terms of the bound are evaluated on the
instance: the counts of bad challenges and the numbers of samples and of transcript queries are
computed by kernel reduction, and the rejection and collision terms bounded in closed form. -/

/-- The number of candidates of the witness search. -/
abbrev budget : ℕ := 2 ^ 30

/-- `collisionBound Q ≤ Q ^ 2 / 2 ^ 256`. -/
theorem collisionBound_le_sq (Q : ℕ) : collisionBound Q ≤ (Q : ℝ) ^ 2 / 2 ^ 256 := by
  unfold collisionBound
  calc ∑ i ∈ Finset.range Q, ((i : ℝ) + 1) / 2 ^ 256
      ≤ ∑ _i ∈ Finset.range Q, (Q : ℝ) / 2 ^ 256 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have : (i : ℝ) + 1 ≤ Q := by
          have := Finset.mem_range.mp hi
          exact_mod_cast this
        gcongr
    _ = (Q : ℝ) ^ 2 / 2 ^ 256 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- `1 / 2 ^ b ≤ 1 / 2 ^ a` for `a ≤ b`. -/
theorem inv_two_pow_le {a b : ℕ} (h : a ≤ b) : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

set_option maxRecDepth 4000 in
theorem rejE_le : rejE ≤ 1 / 2 ^ 200 := by
  have h := ChallengerUniform.rejectProb_rejectionFuel_lt
  rw [div_pow, one_pow, ← pow_mul] at h
  exact h.le.trans (inv_two_pow_le (by norm_num))

theorem bw_size : bw.shards.size = 1 := rfl

/-- The count of bad challenges of the instance's ideal bound, over a commitment `d`. -/
def idealCount (d : Digest) : ℕ :=
  pointBadCount (sysOf d).fri.logBlowup (batchKs (sysOf d) bw 3) + 4 +
    pointBadCount (sysOf d).fri.logBlowup (shardKs (sysOf d) shard 3)

theorem idealCount_eq (d : Digest) : idealCount d = idealCount default := rfl

theorem idealCount_le : idealCount default ≤ 1000 := by decide +kernel

theorem idealPinned_le (d : Digest) :
    idealPinned (sysOf d) table bw ≤ 1000 / 2 ^ 189 + 15 * rejE := by
  have hitems : ((honestBatchItems starkModel (sysOf d) table bw).map Prod.snd).length = 4 := by
    rw [honestBatchItems_eq]; rfl
  have hn : (pointBadCount (sysOf d).fri.logBlowup (batchKs (sysOf d) bw starkModel.extData.d)
      + ((honestBatchItems starkModel (sysOf d) table bw).map Prod.snd).length
      + ∑ h : Fin bw.shards.size,
          pointBadCount (sysOf d).fri.logBlowup (shardKs (sysOf d) (bw.shardAt h)
            starkModel.extData.d) : ℕ) = idealCount d := by
    rw [hitems, Fin.sum_univ_eq_sum_range (fun i => pointBadCount (sysOf d).fri.logBlowup
      (shardKs (sysOf d) (bw.shardAt i) starkModel.extData.d)) bw.shards.size, bw_size,
      Finset.sum_range_one]
    rfl
  unfold idealPinned rejectionTerm
  rw [hn, idealCount_eq, Fp3Model.card_fp3Model, bw_size]
  have hc : (idealCount default : ℝ) ≤ 1000 := by exact_mod_cast idealCount_le
  have hp : (2 : ℝ) ^ 189 ≤ ((Goldilocks.order ^ 3 : ℕ) : ℝ) := by
    have : 2 ^ 189 ≤ Goldilocks.order ^ 3 := by decide
    exact_mod_cast this
  have h1 : (idealCount default : ℝ) / ((Goldilocks.order ^ 3 : ℕ) : ℝ) ≤ 1000 / 2 ^ 189 :=
    div_le_div₀ (by norm_num) hc (by positivity) hp
  have h2 : 3 * (3 + 2 * ((1 : ℕ) : ℝ)) * ChallengerUniform.rejectProb
      ChallengerState.rejectionFuel = 15 * rejE := by
    rw [rejE]; push_cast; ring
  rw [h2]
  linarith

/-- The number of extension samples of the opening prover on the instance's shard. -/
def samples (d : Digest) : ℕ :=
  friSamples false FriParams.v6Binary (starkShapePinned (sysOf d) 3 shard.active shard.logDegrees)

theorem samples_eq (d : Digest) : samples d = samples default := rfl

theorem samples_le : samples default ≤ 1000 := by decide +kernel

theorem powCost_le (d : Digest) :
    powCost (sysOf d) bw budget P.multiArity ≤ 3000 * rejE + 1 / 2 ^ 200 := by
  have hc : powCost (sysOf d) bw budget P.multiArity =
      friCost budget false FriParams.v6Binary
        (starkShapePinned (sysOf d) 3 shard.active shard.logDegrees) := by
    unfold powCost
    exact Fin.sum_univ_one _
  rw [hc, friCost_of_commitPowBits _ rfl]
  have hs : (friSamples false FriParams.v6Binary
      (starkShapePinned (sysOf d) 3 shard.active shard.logDegrees) : ℝ) ≤ 1000 := by
    have := samples_le
    rw [← samples_eq d] at this
    exact_mod_cast this
  have hpow : powFail budget FriParams.v6Binary.queryPowBits ≤ 1 / 2 ^ 200 :=
    (powFail_two_pow_le 20 10 (by norm_num)).trans (inv_two_pow_le (by norm_num))
  have hr := rejE_nonneg
  have h3 : (friSamples false FriParams.v6Binary
      (starkShapePinned (sysOf d) 3 shard.active shard.logDegrees) : ℝ) * (3 * rejE) ≤
      1000 * (3 * rejE) :=
    mul_le_mul_of_nonneg_right hs (by positivity)
  linarith

/-- The number of transcript queries of the honest run with `2 ^ 30` candidates, over a
commitment `d`. -/
def queries (d : Digest) : ℕ := runQueries 1 + powQueries (sysOf d) bw budget false

theorem queries_eq (d : Digest) : queries d = queries default := rfl

theorem queries_le : queries default ≤ 2 ^ 40 := by decide +kernel

theorem collision_le (d : Digest) :
    collisionBound (runQueries bw.shards.size + powQueries (sysOf d) bw budget P.multiArity) ≤
      2 ^ 80 / 2 ^ 256 := by
  have hq : runQueries bw.shards.size + powQueries (sysOf d) bw budget P.multiArity =
      queries d := rfl
  rw [hq]
  refine (collisionBound_le_sq _).trans ?_
  have h : (queries d : ℝ) ≤ 2 ^ 40 := by
    have := queries_le
    rw [← queries_eq d] at this
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ queries d := Nat.cast_nonneg _
  have : (queries d : ℝ) ^ 2 ≤ 2 ^ 80 := by
    have := pow_le_pow_left₀ h0 h 2
    rwa [← pow_mul] at this
  exact div_le_div_of_nonneg_right this (by norm_num)

/-- **The completeness error of the instance with `2 ^ 30` candidates is below `2 ^ -128`**: for
every Merkle oracle `GM`, the honest run with the key generated under `GM` fails with probability
at most `2 ^ -128` over the lazily sampled transcript oracle, and on every transcript oracle on
which it succeeds the pinned byte-level verifier accepts the honest proof. -/
theorem complete_budget (GM : DomainSep.KeyedInput → Digest) :
    let d := rootOf GM
    prob (fun b _ => b = false)
        (honestRunPowC (sysOf d) table (keyOf d) bw P (candsOf budget) GM) [] ≤ 1 / 2 ^ 128 ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowC (sysOf d) table (keyOf d) bw P (candsOf budget) GM).run GT = true →
        P.verifyBytesPinnedOf (mix GM GT) (encodeKey (keyOf d))
          (encodeClaims (witnessClaims bw)) (encodeMessages bw.messages)
          (encodeBatchPinned (honestBytesBatch P (mix GM GT) (keyOf d) (sysOf d) table bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf budget) 0 s b))) =
            true := by
  intro d
  obtain ⟨-, hprob, hacc⟩ := complete_of budget (by norm_num) (by decide) GM
  refine ⟨hprob.trans ?_, hacc⟩
  have h1 := idealPinned_le d
  have h2 := powCost_le d
  have h3 := collision_le d
  have hr := rejE_le
  have hnum : (1000 : ℝ) / 2 ^ 189 + 3015 * (1 / 2 ^ 200) + 1 / 2 ^ 200 + 2 ^ 80 / 2 ^ 256 ≤
      1 / 2 ^ 128 := by norm_num
  linarith

end Cryptix.CertiFRI.Audit128.CompleteWitness
