import CryptixProofs.CertiFRI.Exec.Stark.BaseField
import CryptixProofs.CertiFRI.Exec.Stark.StatementField

/-!
# The statements of a batch with base-field traces

The statements `BatchStatementHolds`, `BatchStatementHoldsField` and their plain forms ask for
tuples of polynomials over the field `K` of the model, an extension of the base field. The
statements of this file add that every coordinate of every tuple has base-field coefficients
(`TuplesBase`), and, in their plain forms, give the stage-1 trace of every pair (shard, active
circuit) as a table of base-field elements, `row → column → F`, on which every zero of the
constraint graph vanishes when evaluated over a ring `R` of base-field values.

## Tables

For a pair `q` with trace height `n = 2 ^ k`, a table `t q : ℕ → ℕ → F` gives on row `r < n` the
fixed and main columns of the circuit in the layout `pre ++ main`. The row values of row `r`
(`tableRow`) read row `r` and row `(r + 1) % n` of the table through `ι : F → R`, no lookup
trace, no public value, and the selectors of the trace domain: `isFirstRow` is `n` on row `0`
and `0` elsewhere, `isLastRow` is `n * g` on row `n - 1` and `0` elsewhere, `isTransition` is
`g ^ r - g⁻¹`, `g` the generator of order `n` of `F`. For Goldilocks, `R = ZMod p`.

`StageOneTables M sys T ι pre w t`: the tuples `w` have base-field coefficients, take on row `r`
the values of the table `t q` (read in `K`), the fixed columns of the table are the fixed traces
`T`, and every zero of every circuit vanishes over `R` on every row of its table.

## Contents

* `TuplesBase`, `IntWitness`, `PlainWitness`.
* `BatchStatementHoldsBase`, `BatchStatementHoldsFieldBase`: the statements with base-field
  tuples.
* `tableRow`, `StageOneTables`, `BatchStatementHoldsPlainBase`,
  `BatchStatementHoldsFieldPlainBase`: the plain statements with base-field tables.
* `exists_stageOneTables`: base-field stage-1 tuples on which the zeros vanish in `K` give the
  tables.
* `FieldWitness.toIntWitness`, `BatchStatementHoldsFieldBase.toInt`: the channel checks turn the
  field statement into the integer one, with the same tuples.
* `BatchStatementHoldsBase.plainBase`, `BatchStatementHoldsFieldBase.plainBase`: the plain forms,
  for plain zeros.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## The statements -/

section Defs

variable (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- **Every coordinate of every tuple of the pairs of the preamble has base-field
coefficients.** -/
def TuplesBase (pre : BatchPreamble F D) {wd : ℕ × ℕ → ℕ}
    (w : ℕ → (p : ℕ × ℕ) → Fin (wd p) → K[X]) : Prop :=
  ∀ q ∈ shardPairs pre, ∀ i n, (w q.1 q.2.2 i).coeff n ∈ Set.range M.base.toModel

/-- What a tuple per pair satisfies in `BatchStatementHolds`: `BatchStatementHolds` is
`∃ w, IntWitness M sys T B pre w` (`batchStatementHolds_iff_intWitness`). -/
def IntWitness (B : BatchBounds) (pre : BatchPreamble F D)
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
  ∃ S R : List (ℤ × List K),
    S.map (fun it => ((it.1 : K), it.2)) =
      sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)) ∧
    (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
    R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre
      fun h p => projTuple1 _ (w h p))).map Prod.snd ∧
    (∀ m, ((netBy id R m : ℤ) : K) = (((receiversOf (batchItemsJT M sys (keyRecv sys) pre
      fun h p => projTuple1 _ (w h p))).filter fun t => t.2 = m).map Prod.fst).sum) ∧
    ((S ++ R).map Prod.snd).Perm
      ((batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)).map Prod.snd) ∧
    IntBalancedBy id (S ++ R) ∧ sentMsgs (S ++ R) = receivedMsgs (S ++ R)

/-- What a stage-1 tuple per pair satisfies in `BatchStatementHoldsPlain`:
`BatchStatementHoldsPlain` is `∃ w, PlainWitness M sys T B pre w`
(`batchStatementHoldsPlain_iff`). -/
def PlainWitness (B : BatchBounds) (pre : BatchPreamble F D) (w : Selection (K := K) sys) :
    Prop :=
  (∀ q ∈ shardPairs pre, ∀ i,
    (w q.1 q.2.2 i).natDegree ≤ 2 ^ q.2.1.logDegrees.getD q.2.2.2 0) ∧
  (∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
    ∀ i : Fin (w1 (sys.circuits.getD q.2.2.1 default)),
      (i : ℕ) < (sys.circuits.getD q.2.2.1 default).preprocessedWidth →
        w q.1 q.2.2 i = fixedInterp M T q.2.2.1 i ∧
          ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
            (w q.1 q.2.2 i).eval (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r) =
              fixedVal M T q.2.2.1 r i) ∧
  (∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
    ∀ z ∈ (sys.circuits.getD q.2.2.1 default).graph.zeros,
      (sweep M.base.toModel (sys.circuits.getD q.2.2.1 default).graph.nodes
        (pointRow (sys.circuits.getD q.2.2.1 default) (2 ^ q.2.1.logDegrees.getD q.2.2.2 0)
          (M.gen (q.2.1.logDegrees.getD q.2.2.2 0))
          { pre := (colsOfTuple (sys.circuits.getD q.2.2.1 default) 0 (w q.1 q.2.2)).pre
            main := (colsOfTuple (sys.circuits.getD q.2.2.1 default) 0 (w q.1 q.2.2)).main
            stage2 := fun _ => 0
            quotient := fun _ => 0 }
          #[] (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r))).getD z 0 = 0) ∧
  ∃ S R : List (ℤ × List K),
    S.map (fun it => ((it.1 : K), it.2)) =
      sendersOf (batchItemsJT M sys (keyRecv sys) pre w) ∧
    (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
    R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre w)).map Prod.snd ∧
    (∀ m, ((netBy id R m : ℤ) : K) = (((receiversOf (batchItemsJT M sys (keyRecv sys) pre
      w)).filter fun t => t.2 = m).map Prod.fst).sum) ∧
    ((S ++ R).map Prod.snd).Perm ((batchItemsJ M sys pre w).map Prod.snd) ∧
    IntBalancedBy id (S ++ R) ∧ sentMsgs (S ++ R) = receivedMsgs (S ++ R)

/-- **The statement of a batch with base-field tuples**: `BatchStatementHolds`, with every
coordinate of every tuple (fixed, main and stage-2) of base-field coefficients. -/
def BatchStatementHoldsBase (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
    IntWitness M sys T B pre w ∧ TuplesBase M pre w

/-- **The statement of a batch with lookup balance in the field and base-field tuples**:
`BatchStatementHoldsField`, with every coordinate of every tuple of base-field coefficients. -/
def BatchStatementHoldsFieldBase (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
    FieldWitness M sys T B pre w ∧ TuplesBase M pre w

variable {R : Type} [CommRing R]

/-- **The row values of row `r` of a stage-1 table** `t : row → column → F` of `2 ^ k` rows, in
the layout `pre ++ main`, read in `R` through `ι`: the fixed and main columns of row `r` and of
row `(r + 1) % 2 ^ k`, a zero lookup trace, no public value, and the selectors of the trace
domain at row `r`, `g` the generator of order `2 ^ k` of `F`. -/
def tableRow (c : Circuit F) (ι : F → R) (k : ℕ) (t : ℕ → ℕ → F) (r : ℕ) : RowValues R where
  preprocessed := Array.ofFn (n := c.preprocessedWidth) fun j => ι (t r j)
  preprocessedNext := Array.ofFn (n := c.preprocessedWidth) fun j => ι (t ((r + 1) % 2 ^ k) j)
  main := Array.ofFn (n := c.mainWidth) fun j => ι (t r (c.preprocessedWidth + j))
  mainNext := Array.ofFn (n := c.mainWidth) fun j =>
    ι (t ((r + 1) % 2 ^ k) (c.preprocessedWidth + j))
  stage2 := Array.ofFn (n := c.stage2Width) fun _ => 0
  stage2Next := Array.ofFn (n := c.stage2Width) fun _ => 0
  publics := #[]
  isFirstRow := if r = 0 then ((2 ^ k : ℕ) : R) else 0
  isLastRow := if r + 1 = 2 ^ k then ((2 ^ k : ℕ) : R) * ι (TwoAdicOps.twoAdicGenerator k) else 0
  isTransition := ι (TwoAdicOps.twoAdicGenerator k) ^ r - ι (TwoAdicOps.twoAdicGenerator k)⁻¹

/-- **The stage-1 tables of a batch**, one per pair `q` (shard, header, active circuit), of
`2 ^ k` rows, `k` the log trace height of the pair:

* every coordinate of every tuple `w` has base-field coefficients;
* on row `r`, coordinate `i` of the tuple takes the value of entry `i` of row `r` of the table;
* for a circuit with a fixed trace, the fixed columns of the table are its fixed trace in `T`;
* on every row, every zero of the graph of the circuit vanishes in `R`, evaluated on the row
  values of the table (`tableRow`), with the constants of the graph read through `ι`. -/
def StageOneTables (ι : F → R) (pre : BatchPreamble F D) (w : Selection (K := K) sys)
    (t : ℕ × ShardHeader F D × (ℕ × ℕ) → ℕ → ℕ → F) : Prop :=
  TuplesBase M pre w ∧
  (∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
    ∀ i : Fin (w1 (sys.circuits.getD q.2.2.1 default)),
      (w q.1 q.2.2 i).eval (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r) =
        M.base.toModel (t q r i)) ∧
  (∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
    ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ i < (sys.circuits.getD q.2.2.1 default).preprocessedWidth,
        t q r i = ((fixedRows T q.2.2.1).getD r #[]).getD i 0) ∧
  (∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
    ∀ z ∈ (sys.circuits.getD q.2.2.1 default).graph.zeros,
      (sweep ι (sys.circuits.getD q.2.2.1 default).graph.nodes
        (tableRow (sys.circuits.getD q.2.2.1 default) ι (q.2.1.logDegrees.getD q.2.2.2 0) (t q)
          r)).getD z 0 = 0)

/-- **The plain statement of a batch with base-field tables**: stage-1 tuples satisfying
`BatchStatementHoldsPlain` (degrees, fixed columns, zeros on every row in `K`, integer lookup
balance) and base-field tables for them (`StageOneTables`). -/
def BatchStatementHoldsPlainBase (ι : F → R) (B : BatchBounds) (pre : BatchPreamble F D) :
    Prop :=
  ∃ (w : Selection (K := K) sys) (t : ℕ × ShardHeader F D × (ℕ × ℕ) → ℕ → ℕ → F),
    PlainWitness M sys T B pre w ∧ StageOneTables M sys T ι pre w t

/-- **The plain statement of a batch with lookup balance in the field and base-field tables**:
stage-1 tuples satisfying `FieldWitnessPlain` and base-field tables for them
(`StageOneTables`). -/
def BatchStatementHoldsFieldPlainBase (ι : F → R) (B : BatchBounds) (pre : BatchPreamble F D) :
    Prop :=
  ∃ (w : Selection (K := K) sys) (t : ℕ × ShardHeader F D × (ℕ × ℕ) → ℕ → ℕ → F),
    FieldWitnessPlain M sys T B pre w ∧ StageOneTables M sys T ι pre w t

end Defs

variable {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}

/-! ## Relations between the statements -/

theorem batchStatementHolds_iff_intWitness {B : BatchBounds} {pre : BatchPreamble F D} :
    BatchStatementHolds M sys T B pre ↔ ∃ w, IntWitness M sys T B pre w :=
  Iff.rfl

theorem batchStatementHoldsPlain_iff {B : BatchBounds} {pre : BatchPreamble F D} :
    BatchStatementHoldsPlain M sys T B pre ↔ ∃ w, PlainWitness M sys T B pre w :=
  Iff.rfl

theorem BatchStatementHoldsBase.holds {B : BatchBounds} {pre : BatchPreamble F D}
    (h : BatchStatementHoldsBase M sys T B pre) : BatchStatementHolds M sys T B pre :=
  let ⟨w, hw, _⟩ := h
  ⟨w, hw⟩

omit [DecidableEq K] in
theorem BatchStatementHoldsFieldBase.holds {B : BatchBounds} {pre : BatchPreamble F D}
    (h : BatchStatementHoldsFieldBase M sys T B pre) : BatchStatementHoldsField M sys T B pre :=
  let ⟨w, hw, _⟩ := h
  ⟨w, hw⟩

theorem BatchStatementHoldsPlainBase.holds {R : Type} [CommRing R] {ι : F → R}
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : BatchStatementHoldsPlainBase M sys T ι B pre) : BatchStatementHoldsPlain M sys T B pre :=
  let ⟨w, _, hw, _⟩ := h
  ⟨w, hw⟩

omit [DecidableEq K] in
theorem BatchStatementHoldsFieldPlainBase.holds {R : Type} [CommRing R] {ι : F → R}
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : BatchStatementHoldsFieldPlainBase M sys T ι B pre) :
    BatchStatementHoldsFieldPlain M sys T B pre :=
  let ⟨w, _, hw, _⟩ := h
  ⟨w, hw⟩

omit [DecidableEq K] in
/-- The stage-1 projections of base-field tuples are base-field tuples. -/
theorem TuplesBase.proj {pre : BatchPreamble F D}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : TuplesBase M pre w) : TuplesBase M pre fun h p => projTuple1 _ (w h p) :=
  fun q hq _ n => h q hq _ n

/-- **With the channel checks, the field witness gives the integer witness**, for the same
tuples. -/
theorem FieldWitness.toIntWitness {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : FieldWitness M sys T B pre w) (hkey : balanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    IntWitness M sys T B pre w := by
  obtain ⟨hdeg, hfix, hcon, hlift, hbal⟩ := h
  rw [balanceKeyOk, Bool.and_eq_true, decide_eq_true_eq] at hkey
  obtain ⟨hprea, -⟩ := statementOk_spec hstmt
  obtain ⟨S, hS, hW, htab⟩ := exists_tableBalance_of_hasArity
    (by rw [map_snd_batchItemsJT]; exact fieldBalancedBy_of_balanced hbal)
    (hlift (messagesUnitOk_of_statementOk hstmt)) hkey.2 1
    (chanArity M.base.toModel (keyChans sys)) (hasArity_batchItemsJT hkey.1 hprea _ _)
  obtain ⟨R, hR, hsum, hint, hsent⟩ := htab.exists_intBalanced
  refine ⟨hdeg, hfix, hcon, S, R, hS, hW, hR,
    fun m => (hsum m).trans (sum_filter_decide_congr _ _ _ _ _), ?_, hint, hsent⟩
  have hSsnd : S.map Prod.snd = (sendersOf (batchItemsJT M sys (keyRecv sys) pre
      fun h p => projTuple1 _ (w h p))).map Prod.snd := by
    rw [← hS, List.map_map]
    rfl
  rw [List.map_append, hSsnd, hR, ← List.map_append,
    ← map_snd_batchItemsJT M sys (keyRecv sys)]
  exact (perm_senders_append_receivers _).map Prod.snd

/-- **With the channel checks, the field statement with base-field tuples gives the integer
statement with base-field tuples.** -/
theorem BatchStatementHoldsFieldBase.toInt {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D} (h : BatchStatementHoldsFieldBase M sys T B pre)
    (hkey : balanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    BatchStatementHoldsBase M sys T B pre :=
  let ⟨w, hw, hb⟩ := h
  ⟨w, hw.toIntWitness hkey hstmt, hb⟩

/-- **For plain zeros, the integer witness gives the plain witness** of its stage-1
projections, when every active circuit has the height of its fixed trace. -/
theorem IntWitness.plain {B : BatchBounds} {pre : BatchPreamble F D}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : IntWitness M sys T B pre w)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight) :
    PlainWitness M sys T B pre fun h p => projTuple1 _ (w h p) := by
  obtain ⟨hdeg, hfix, ⟨β, γ, acc0, accs, hfail⟩, hbal⟩ := h
  refine ⟨fun q hq i => hdeg q hq _,
    fun q hq hs i hi => ⟨hfix q hq hs _ hi, fun r hr => ?_⟩, ?_, hbal⟩
  · obtain ⟨-, hph, htwo, hrows⟩ := fixedTraceOk_spec hT hs
    have hk : fixedLog T q.2.2.1 = q.2.1.logDegrees.getD q.2.2.2 0 := by
      rcases hheights q hq with h0 | h2
      · rw [h0] at hph
        exact absurd hph (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)).symm
      · rw [fixedLog, hrows, ← h2, Nat.log2_two_pow]
    have hlog : fixedLog T q.2.2.1 ≤ TwoAdicOps.twoAdicity (F := F) := by
      rw [fixedLog, hrows]
      omega
    have hval := eval_fixedInterp M T q.2.2.1 i hlog (by rw [hk]; exact hr)
    rw [hk] at hval
    show (w q.1 q.2.2 (Fin.castLE (w1_le_w12 _) i)).eval _ = _
    rw [hfix q hq hs _ hi]
    exact hval
  intro q hq r hr z hz
  obtain ⟨k, hnodes, hzeros⟩ := Admissible.constraintsPlainOk_sound_getD hplainC q.2.2.1
  have hzk := hzeros z hz
  obtain ⟨hpre, hmain⟩ := colsOfTuple_projTuple1 (sys.circuits.getD q.2.2.1 default) 0
    (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2)
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hz
  have hval : (circRowVals M sys q.2.1.logDegrees β γ (acc0 q) (accs q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default)
        (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))
      (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r)).getD i 0 = 0 := by
    by_contra hne
    exact hfail q hq ⟨r, hr, i, hne⟩
  rw [circRowVals, getD_constraintVals_zero _ _ _ _ _ _ hi,
    Array.getD_eq_getD_getElem? (xs := (sys.circuits.getD q.2.2.1 default).graph.zeros),
    Array.getElem?_eq_getElem hi, Option.getD_some] at hval
  refine (getD_sweep_congr_of_plain _ _ k hnodes ?_ hzk).trans hval
  exact ⟨by simp only [pointRow, hpre], by simp only [pointRow, hpre],
    by simp only [pointRow, hmain], by simp only [pointRow, hmain], rfl, rfl, rfl⟩

/-! ## The tables -/

omit [DecidableEq K] in
/-- **Base-field stage-1 tuples give base-field tables.** Let `ι : F → R` be read in `K`
through an injective ring homomorphism `φ` (`φ (ι a) = M.base.toModel a`). Let the stage-1
tuples `w` of the pairs of a preamble have base-field coefficients, let their fixed coordinates
take on every row the entries of the fixed traces, and let every zero vanish in `K` on every row
of their columns. If every trace height `2 ^ k` of the preamble exists in the field, there are
stage-1 tables of base-field elements for `w`, on which every zero vanishes in `R`. -/
theorem exists_stageOneTables {R : Type} [CommRing R] {ι : F → R} {φ : R →+* K}
    (hφ : Function.Injective φ) (hι : ∀ a, φ (ι a) = M.base.toModel a) {pre : BatchPreamble F D}
    {w : Selection (K := K) sys} (hbase : TuplesBase M pre w)
    (hfix : ∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
      ∀ i : Fin (w1 (sys.circuits.getD q.2.2.1 default)),
        (i : ℕ) < (sys.circuits.getD q.2.2.1 default).preprocessedWidth →
          w q.1 q.2.2 i = fixedInterp M T q.2.2.1 i ∧
            ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
              (w q.1 q.2.2 i).eval (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r) =
                fixedVal M T q.2.2.1 r i)
    (hzero : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ z ∈ (sys.circuits.getD q.2.2.1 default).graph.zeros,
        (sweep M.base.toModel (sys.circuits.getD q.2.2.1 default).graph.nodes
          (pointRow (sys.circuits.getD q.2.2.1 default) (2 ^ q.2.1.logDegrees.getD q.2.2.2 0)
            (M.gen (q.2.1.logDegrees.getD q.2.2.2 0))
            { pre := (colsOfTuple (sys.circuits.getD q.2.2.1 default) 0 (w q.1 q.2.2)).pre
              main := (colsOfTuple (sys.circuits.getD q.2.2.1 default) 0 (w q.1 q.2.2)).main
              stage2 := fun _ => 0
              quotient := fun _ => 0 }
            #[] (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r))).getD z 0 = 0)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∃ t, StageOneTables M sys T ι pre w t := by
  classical
  have hinv : ∀ x ∈ Set.range M.base.toModel, M.base.toModel (baseOf M x) = x :=
    fun x hx => @Function.invFun_eq F K ⟨0⟩ M.base.toModel x hx
  let val : ℕ × ShardHeader F D × (ℕ × ℕ) → ℕ → ℕ → K := fun q r i =>
    if hi : i < w1 (sys.circuits.getD q.2.2.1 default) then
      (w q.1 q.2.2 ⟨i, hi⟩).eval (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r)
    else 0
  let t : ℕ × ShardHeader F D × (ℕ × ℕ) → ℕ → ℕ → F := fun q r i =>
    if (sys.preprocessedIndices.getD q.2.2.1 none).isSome ∧
        i < (sys.circuits.getD q.2.2.1 default).preprocessedWidth then
      ((fixedRows T q.2.2.1).getD r #[]).getD i 0
    else baseOf M (val q r i)
  have hval : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ i : Fin (w1 (sys.circuits.getD q.2.2.1 default)),
        (w q.1 q.2.2 i).eval (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r) =
          M.base.toModel (t q r i) := by
    intro q hq r hr i
    simp only [t]
    split_ifs with hc
    · exact (hfix q hq hc.1 i hc.2).2 r hr
    · have hmem : (w q.1 q.2.2 i).eval (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r) ∈
          Set.range M.base.toModel :=
        eval_mem_base_of_coeff_mem (hbase q hq i)
          (mem_baseField.mp ((baseField M).pow_mem (Set.mem_range_self _) r))
      simp only [val, i.isLt, ↓reduceDIte]
      exact (hinv _ hmem).symm
  refine ⟨t, hbase, hval, fun q hq hs r hr i hi => ?_, fun q hq r hr z hz => ?_⟩
  · simp only [t, hs, hi, and_self, ↓reduceIte]
  -- The zeros, in `R`.
  set c := sys.circuits.getD q.2.2.1 default with hc
  set k := q.2.1.logDegrees.getD q.2.2.2 0 with hk
  set gF := TwoAdicOps.twoAdicGenerator (F := F) k with hgF
  have hprim : IsPrimitiveRoot (M.gen k) (2 ^ k) := M.generator k (htwo q hq)
  have hφι : (fun a => φ (ι a)) = M.base.toModel := funext hι
  have hcol : ∀ r' < 2 ^ k, ∀ i : Fin (w1 c),
      (w q.1 q.2.2 i).eval (M.gen k ^ r') = φ (ι (t q r' i)) := fun r' hr' i => by
    rw [hι]; exact hval q hq r' hr' i
  have hnext : M.gen k ^ r * M.gen k = M.gen k ^ ((r + 1) % 2 ^ k) := by
    rw [← pow_succ]
    conv_lhs => rw [← Nat.mod_add_div (r + 1) (2 ^ k), pow_add, pow_mul, hprim.pow_eq_one,
      one_pow, mul_one]
  have hlt : (r + 1) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hrow : mapRow φ (tableRow c ι k (t q) r) =
      pointRow c (2 ^ k) (M.gen k)
        { pre := (colsOfTuple c 0 (w q.1 q.2.2)).pre
          main := (colsOfTuple c 0 (w q.1 q.2.2)).main
          stage2 := fun _ => 0
          quotient := fun _ => 0 } #[] (M.gen k ^ r) := by
    have hpw : c.preprocessedWidth ≤ w1 c := Nat.le_add_right _ _
    have hmj : ∀ j : Fin c.mainWidth, c.preprocessedWidth + ↑j < w1 c :=
      fun j => Nat.add_lt_add_left j.isLt _
    simp only [mapRow, tableRow, pointRow, Array.map_ofFn, Function.comp_def]
    congr 1
    · congr 1; funext j
      rw [colsOfTuple_pre c 0 _ j.isLt (lt_of_lt_of_le j.isLt hpw), hcol r hr]
    · congr 1; funext j
      rw [colsOfTuple_pre c 0 _ j.isLt (lt_of_lt_of_le j.isLt hpw), hnext, hcol _ hlt]
    · congr 1; funext j
      rw [colsOfTuple_main c 0 _ j.isLt (hmj j), hcol r hr]
    · congr 1; funext j
      rw [colsOfTuple_main c 0 _ j.isLt (hmj j), hnext, hcol _ hlt]
    · congr 1; funext j
      rw [map_zero, eval_zero]
    · congr 1; funext j
      rw [map_zero, eval_zero]
    · exact Array.map_empty
    · rw [selector_first_pow hprim hr]
      split_ifs <;> simp [map_ofNat]
    · rw [selector_last_pow hprim hr]
      split_ifs
      · rw [map_mul, map_natCast, hι]; rfl
      · exact map_zero φ
    · rw [map_sub, map_pow, hι, hι, M.base.map_inv]; rfl
  refine hφ ?_
  rw [map_zero, ← getD_sweep_mapRow, hφι, hrow]
  exact hzero q hq r hr z hz

/-! ## The plain statements with tables -/

/-- **For plain zeros, the integer statement with base-field tuples gives the plain statement
with base-field tables**, when every active circuit has the height of its fixed trace and every
trace height exists in the field. -/
theorem BatchStatementHoldsBase.plainBase {R : Type} [CommRing R] {ι : F → R} {φ : R →+* K}
    (hφ : Function.Injective φ) (hι : ∀ a, φ (ι a) = M.base.toModel a)
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : BatchStatementHoldsBase M sys T B pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F)) :
    BatchStatementHoldsPlainBase M sys T ι B pre := by
  obtain ⟨w, hw, hb⟩ := h
  have hp := hw.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables hφ hι hb.proj hp.2.1 hp.2.2.1 htwo
  exact ⟨_, t, hp, ht⟩

/-- **For plain zeros, the field statement with base-field tuples gives the plain field statement
with base-field tables**, when every active circuit has the height of its fixed trace and every
trace height exists in the field. -/
theorem BatchStatementHoldsFieldBase.plainBase {R : Type} [CommRing R] {ι : F → R}
    {φ : R →+* K} (hφ : Function.Injective φ) (hι : ∀ a, φ (ι a) = M.base.toModel a)
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : BatchStatementHoldsFieldBase M sys T B pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F)) :
    BatchStatementHoldsFieldPlainBase M sys T ι B pre := by
  obtain ⟨w, hw, hb⟩ := h
  have hp := hw.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables hφ hι hb.proj hp.2.1 hp.2.2.1 htwo
  exact ⟨_, t, hp, ht⟩

end Cryptix.CertiFRI.Exec.Stark
