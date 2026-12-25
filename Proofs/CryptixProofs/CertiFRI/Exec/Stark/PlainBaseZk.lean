import CryptixProofs.CertiFRI.Exec.Stark.FixedFamilyZkBase

/-!
# The plain statements of a one-shard hiding batch, with base-field tables

For a key whose zeros are plain (`Admissible.constraintsPlainOk`), every zero of a graph reads
only the fixed and main columns of a row, its selectors and constants: the constraints hold on
every row with a zero lookup trace and without any challenge. This file states the hiding
statements in that form, with the stage-1 traces as tables of base-field elements, as
`BatchStatementHoldsFieldPlainBase` does for the batches of the non-hiding verifier
(`verified128/batch5a`, `Exec/Stark/BaseFieldStatement.lean`).

## Tables

For active circuit `i` of a shard with a trace of `2 ^ k` rows, a table `t i : ℕ → ℕ → F` gives
on row `r < 2 ^ k` the fixed and main columns of the circuit in the layout `pre ++ main`. The row
values of row `r` (`tableRowZk`) read row `r` and row `(r + 1) % 2 ^ k` of the table through
`ι : F → R`, no lookup trace, no public value, and the selectors of the trace domain of order
`2 ^ k` of `F`. For Goldilocks, `R = ZMod p` and `ι = Goldilocks.toZMod`.

`StageOneTablesZk M sys ι hdr V t`: the tuple `V` has base-field coefficients, takes on row `r`
of the trace domain the values of the table `t` (read in `K`), and every zero of every circuit
vanishes over `R` on every row of its table. `FixedTablesZk T hdr t`: for a circuit with a fixed
trace, the fixed columns of its table are its fixed trace in `T`.

A hiding tuple has degree at most `2 ^ (k + 1)`, twice the trace height: its values on the trace
domain, and so the tables, are what the trace commits to; the coefficients beyond `2 ^ k` are the
randomness of the hiding commitment.

## Main definitions

* `PlainZerosZk`, `tableRowZk`, `StageOneTablesZk`, `FixedTablesZk`.
* `OneShardStatementHoldsFieldPlainBaseZk`, `OneShardStatementHoldsIntPlainBaseZk`: for keys
  without fixed traces; `OneShardStatementHoldsFieldPlainFixedBaseZk`,
  `OneShardStatementHoldsIntPlainFixedBaseZk`: for keys generated from the fixed traces `T`.

## Main results

* `exists_tableZk`: base-field stage-1 polynomials on whose columns the zeros vanish in `K` on
  every row of a trace domain in the field give a base-field table on which the zeros vanish in
  `R`.
* `OneShardStatementHoldsFieldLiftBaseZk.plainBase`, `OneShardStatementHoldsIntBaseZk.plainBase`,
  `OneShardStatementHoldsFieldLiftFixedBaseZk.plainBase`,
  `OneShardStatementHoldsIntFixedBaseZk.plainBase`: for plain zeros, a preamble within the bounds
  and trace heights within the two-adic subgroup, the plain statements with tables.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

/-! ## Tables -/

/-- **The row values of row `r` of a stage-1 table** `t : row → column → F` of `2 ^ k` rows, in
the layout `pre ++ main`, read in `R` through `ι`: the fixed and main columns of row `r` and of
row `(r + 1) % 2 ^ k`, a zero lookup trace, no public value, and the selectors of the trace
domain at row `r`, `g` the generator of order `2 ^ k` of `F`. -/
def tableRowZk {F R : Type} [FieldOps F] [TwoAdicOps F] [CommRing R] (c : Circuit F) (ι : F → R)
    (k : ℕ) (t : ℕ → ℕ → F) (r : ℕ) : RowValues R where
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

/-- **Base-field stage-1 polynomials give a base-field table.** Let `ι : F → R` be read in `K`
through an injective ring homomorphism `φ`. Let `s` be a stage-1 tuple of circuit `c` with
base-field coefficients, on whose fixed and main columns every zero vanishes in `K` on every row
of the trace domain of order `2 ^ k`, a height that exists in the field, and let `s` take on the
columns `j` with `P j` the values `u r j`. Then there is a table `t` of base-field elements whose
entries `s` takes on the rows of the trace domain, equal to `u` on the columns with `P`, on which
every zero vanishes in `R`. -/
theorem exists_tableZk {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] {M : StarkModel F EF K} {R : Type}
    [CommRing R] {ι : F → R} {φ : R →+* K} (hφ : Function.Injective φ)
    (hι : ∀ a, φ (ι a) = M.base.toModel a) (c : Circuit F) {k : ℕ}
    (hk : k ≤ TwoAdicOps.twoAdicity (F := F)) (s : Fin (w1 c) → K[X])
    (hbase : ∀ j n, (s j).coeff n ∈ Set.range M.base.toModel) (P : ℕ → Prop) (u : ℕ → ℕ → F)
    (hu : ∀ r < 2 ^ k, ∀ j : Fin (w1 c), P j → (s j).eval (M.gen k ^ r) = M.base.toModel (u r j))
    (hzero : ∀ r < 2 ^ k, ∀ z ∈ c.graph.zeros,
      (sweep M.base.toModel c.graph.nodes
        (pointRow c (2 ^ k) (M.gen k)
          { pre := (colsOfTuple c 0 s).pre
            main := (colsOfTuple c 0 s).main
            stage2 := fun _ => 0
            quotient := fun _ => 0 }
          #[] (M.gen k ^ r))).getD z 0 = 0) :
    ∃ t : ℕ → ℕ → F,
      (∀ r < 2 ^ k, ∀ j : Fin (w1 c), (s j).eval (M.gen k ^ r) = M.base.toModel (t r j)) ∧
      (∀ r < 2 ^ k, ∀ j : ℕ, P j → t r j = u r j) ∧
      (∀ r < 2 ^ k, ∀ z ∈ c.graph.zeros,
        (sweep ι c.graph.nodes (tableRowZk c ι k t r)).getD z 0 = 0) := by
  classical
  have hinv : ∀ x ∈ Set.range M.base.toModel, M.base.toModel (baseOf M x) = x :=
    fun x hx => @Function.invFun_eq F K ⟨0⟩ M.base.toModel x hx
  let val : ℕ → ℕ → K := fun r i =>
    if hi : i < w1 c then (s ⟨i, hi⟩).eval (M.gen k ^ r) else 0
  let t : ℕ → ℕ → F := fun r i => if P i then u r i else baseOf M (val r i)
  have hval : ∀ r < 2 ^ k, ∀ i : Fin (w1 c),
      (s i).eval (M.gen k ^ r) = M.base.toModel (t r i) := by
    intro r hr i
    simp only [t]
    split_ifs with hc
    · exact hu r hr i hc
    · have hmem : (s i).eval (M.gen k ^ r) ∈ Set.range M.base.toModel :=
        mem_baseField.mp (eval_mem_subfield_of_coeff_memZk (baseField M)
          (fun n => mem_baseField.mpr (hbase i n))
          ((baseField M).pow_mem (Set.mem_range_self _) r))
      simp only [val, i.isLt, ↓reduceDIte]
      exact (hinv _ hmem).symm
  refine ⟨t, hval, fun r _ j hj => by simp only [t, hj, ↓reduceIte], fun r hr z hz => ?_⟩
  have hprim : IsPrimitiveRoot (M.gen k) (2 ^ k) := M.generator k hk
  have hφι : (fun a => φ (ι a)) = M.base.toModel := funext hι
  have hcol : ∀ r' < 2 ^ k, ∀ i : Fin (w1 c),
      (s i).eval (M.gen k ^ r') = φ (ι (t r' i)) := fun r' hr' i => by
    rw [hι]; exact hval r' hr' i
  have hnext : M.gen k ^ r * M.gen k = M.gen k ^ ((r + 1) % 2 ^ k) := by
    rw [← pow_succ]
    conv_lhs => rw [← Nat.mod_add_div (r + 1) (2 ^ k), pow_add, pow_mul, hprim.pow_eq_one,
      one_pow, mul_one]
  have hlt : (r + 1) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hrow : mapRow φ (tableRowZk c ι k t r) =
      pointRow c (2 ^ k) (M.gen k)
        { pre := (colsOfTuple c 0 s).pre
          main := (colsOfTuple c 0 s).main
          stage2 := fun _ => 0
          quotient := fun _ => 0 } #[] (M.gen k ^ r) := by
    have hpw : c.preprocessedWidth ≤ w1 c := Nat.le_add_right _ _
    have hmj : ∀ j : Fin c.mainWidth, c.preprocessedWidth + ↑j < w1 c :=
      fun j => Nat.add_lt_add_left j.isLt _
    simp only [mapRow, tableRowZk, pointRow, Array.map_ofFn, Function.comp_def]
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
  exact hzero r hr z hz

/-! ## The statements -/

section Defs

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] (M : StarkModel F EF K) (sys : System F D)

/-- **The plain zeros of a one-shard hiding tuple**: every zero of every graph vanishes on every
row of the fixed and main coordinates alone, evaluated without lookup trace, public values or
challenges. -/
def PlainZerosZk (hdr : ShardHeader F D) (V : ShardTuple sys hdr.active w12 K) : Prop :=
  ∀ (i : Fin (activeIndices hdr.active).length) (r : ℕ),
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
          #[] (M.gen (hdr.logDegrees.getD i.val 0) ^ r))).getD z 0 = 0

/-- **The stage-1 tables of a one-shard hiding tuple**, one per active circuit `i`, of `2 ^ k`
rows:

* every coordinate of the tuple `V` has base-field coefficients;
* on row `r` of the trace domain, stage-1 coordinate `j` of `V i` takes the value of entry `j`
  of row `r` of the table `t i`;
* on every row, every zero of the graph of the circuit vanishes in `R`, evaluated on the row
  values of the table (`tableRowZk`), with the constants of the graph read through `ι`. -/
def StageOneTablesZk {R : Type} [CommRing R] (ι : F → R) (hdr : ShardHeader F D)
    (V : ShardTuple sys hdr.active w12 K) (t : Fin (activeIndices hdr.active).length → ℕ → ℕ → F) :
    Prop :=
  TupleBaseZk M sys V ∧
  (∀ (i : Fin (activeIndices hdr.active).length), ∀ r < 2 ^ hdr.logDegrees.getD i.val 0,
    ∀ j : Fin (w1 (sys.circuits.getD (activeIndices hdr.active)[i] default)),
      (projTuple1 _ (V i) j).eval (M.gen (hdr.logDegrees.getD i.val 0) ^ r) =
        M.base.toModel (t i r j)) ∧
  (∀ (i : Fin (activeIndices hdr.active).length), ∀ r < 2 ^ hdr.logDegrees.getD i.val 0,
    ∀ z ∈ (sys.circuits.getD (activeIndices hdr.active)[i] default).graph.zeros,
      (sweep ι (sys.circuits.getD (activeIndices hdr.active)[i] default).graph.nodes
        (tableRowZk (sys.circuits.getD (activeIndices hdr.active)[i] default) ι
          (hdr.logDegrees.getD i.val 0) (t i) r)).getD z 0 = 0)

/-- **The fixed columns of the tables are the fixed traces `T`**, for every active circuit with
a fixed trace. -/
def FixedTablesZk (T : FixedTrace F) (hdr : ShardHeader F D)
    (t : Fin (activeIndices hdr.active).length → ℕ → ℕ → F) : Prop :=
  ∀ i : Fin (activeIndices hdr.active).length,
    (sys.preprocessedIndices.getD (activeIndices hdr.active)[i] none).isSome →
    ∀ r < 2 ^ hdr.logDegrees.getD i.val 0,
      ∀ j < (sys.circuits.getD (activeIndices hdr.active)[i] default).preprocessedWidth,
        t i r j = ((fixedRows T (activeIndices hdr.active)[i]).getD r #[]).getD j 0

/-- **The plain statement of a one-shard hiding batch with lookup balance in the field and
base-field tables**: the preamble has a single header `hdr`, with a tuple `V` and tables `t` such
that the zeros of every circuit vanish on every row of the fixed and main coordinates without
challenges (`PlainZerosZk`), `V` satisfies `FieldWitnessZk` (degrees, constraints at some
challenges, the sender bound, balance in the field), and `t` are base-field tables of `V` on
which every zero vanishes in `R` (`StageOneTablesZk`). -/
def OneShardStatementHoldsFieldPlainBaseZk {R : Type} [CommRing R] (ι : F → R)
    (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ (V : ShardTuple sys hdr.active w12 K)
      (t : Fin (activeIndices hdr.active).length → ℕ → ℕ → F),
      PlainZerosZk M sys hdr V ∧ FieldWitnessZk M sys B pre hdr V ∧
        StageOneTablesZk M sys ι hdr V t

/-- **The plain statement of a one-shard hiding batch with integer lookup balance and base-field
tables**: `OneShardStatementHoldsFieldPlainBaseZk` with `IntWitnessZk` in place of
`FieldWitnessZk`. -/
def OneShardStatementHoldsIntPlainBaseZk {R : Type} [CommRing R] (ι : F → R)
    (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ (V : ShardTuple sys hdr.active w12 K)
      (t : Fin (activeIndices hdr.active).length → ℕ → ℕ → F),
      PlainZerosZk M sys hdr V ∧ IntWitnessZk M sys B pre hdr V ∧
        StageOneTablesZk M sys ι hdr V t

/-- **The plain statement of a one-shard hiding batch for a key generated from `T`, with lookup
balance in the field and base-field tables**: `OneShardStatementHoldsFieldPlainBaseZk` with the
fixed coordinates of the tuple the interpolants of `T` and the fixed columns of the tables the
fixed traces. -/
def OneShardStatementHoldsFieldPlainFixedBaseZk (T : FixedTrace F) {R : Type} [CommRing R]
    (ι : F → R) (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ (V : ShardTuple sys hdr.active w12 K)
      (t : Fin (activeIndices hdr.active).length → ℕ → ℕ → F),
      FixedZk M sys T hdr V ∧ PlainZerosZk M sys hdr V ∧ FieldWitnessZk M sys B pre hdr V ∧
        StageOneTablesZk M sys ι hdr V t ∧ FixedTablesZk sys T hdr t

/-- **The plain statement of a one-shard hiding batch for a key generated from `T`, with integer
lookup balance and base-field tables.** -/
def OneShardStatementHoldsIntPlainFixedBaseZk (T : FixedTrace F) {R : Type} [CommRing R]
    (ι : F → R) (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ (V : ShardTuple sys hdr.active w12 K)
      (t : Fin (activeIndices hdr.active).length → ℕ → ℕ → F),
      FixedZk M sys T hdr V ∧ PlainZerosZk M sys hdr V ∧ IntWitnessZk M sys B pre hdr V ∧
        StageOneTablesZk M sys ι hdr V t ∧ FixedTablesZk sys T hdr t

end Defs

/-! ## From the statements with base-field tuples -/

section Derive

/-- **For plain zeros, the zeros at some challenges give the plain zeros.** -/
theorem plainZerosZk_of_zerosZk {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {M : StarkModel F EF K} {sys : System F D} (hplainC : Admissible.constraintsPlainOk sys = true)
    {hdr : ShardHeader F D} {V : ShardTuple sys hdr.active w12 K} {β γ acc0 : K}
    {accs : Array K} (h : ZerosZk M sys hdr V β γ acc0 accs) : PlainZerosZk M sys hdr V := by
  intro i r hr z hz
  obtain ⟨k, hnodes, hzeros⟩ :=
    Admissible.constraintsPlainOk_sound_getD hplainC (activeIndices hdr.active)[i]
  have hzk := hzeros z hz
  obtain ⟨hpre, hmain⟩ := colsOfTuple_projTuple1
    (sys.circuits.getD (activeIndices hdr.active)[i] default) 0 0 (V i)
  refine (getD_sweep_congr_of_plain _ _ k hnodes ?_ hzk).trans (h i r hr z hz)
  exact ⟨by simp only [pointRow, hpre], by simp only [pointRow, hpre],
    by simp only [pointRow, hmain], by simp only [pointRow, hmain], rfl, rfl, rfl⟩

/-- **The tables of a one-shard hiding tuple**: a tuple with base-field coefficients and plain
zeros, with every trace height within the two-adic subgroup, has stage-1 tables, equal to `u` on
the columns with `P`. -/
theorem exists_stageOneTablesZk {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {M : StarkModel F EF K} {sys : System F D} {R : Type} [CommRing R] {ι : F → R} {φ : R →+* K}
    (hφ : Function.Injective φ) (hι : ∀ a, φ (ι a) = M.base.toModel a)
    {hdr : ShardHeader F D} {V : ShardTuple sys hdr.active w12 K} (hbase : TupleBaseZk M sys V)
    (hpz : PlainZerosZk M sys hdr V)
    (htwo : ∀ i : Fin (activeIndices hdr.active).length,
      hdr.logDegrees.getD i.val 0 ≤ TwoAdicOps.twoAdicity (F := F))
    (P : Fin (activeIndices hdr.active).length → ℕ → Prop)
    (u : Fin (activeIndices hdr.active).length → ℕ → ℕ → F)
    (hu : ∀ i, ∀ r < 2 ^ hdr.logDegrees.getD i.val 0,
      ∀ j : Fin (w1 (sys.circuits.getD (activeIndices hdr.active)[i] default)), P i j →
        (projTuple1 _ (V i) j).eval (M.gen (hdr.logDegrees.getD i.val 0) ^ r) =
          M.base.toModel (u i r j)) :
    ∃ t, StageOneTablesZk M sys ι hdr V t ∧
      ∀ i, ∀ r < 2 ^ hdr.logDegrees.getD i.val 0, ∀ j, P i j → t i r j = u i r j := by
  have h := fun i : Fin (activeIndices hdr.active).length =>
    exists_tableZk hφ hι (sys.circuits.getD (activeIndices hdr.active)[i] default) (htwo i)
      (projTuple1 _ (V i)) (fun j n => hbase i (Fin.castLE (w1_le_w12 _) j) n) (P i) (u i)
      (hu i) (fun r hr => hpz i r hr)
  choose t ht using h
  exact ⟨t, ⟨hbase, fun i => (ht i).1, fun i => (ht i).2.2⟩, fun i => (ht i).2.1⟩

/-- The tables of a tuple for a key generated from `T`: the fixed columns are the fixed
traces. -/
theorem exists_stageOneTablesFixedZk {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {M : StarkModel F EF K} {sys : System F D} {R : Type} [CommRing R] {ι : F → R} {φ : R →+* K}
    (hφ : Function.Injective φ) (hι : ∀ a, φ (ι a) = M.base.toModel a) {T : FixedTrace F}
    (hT : fixedTraceOkZk sys T = true) {hdr : ShardHeader F D}
    (hheights : ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight)
    {V : ShardTuple sys hdr.active w12 K} (hfix : FixedZk M sys T hdr V)
    (hbase : TupleBaseZk M sys V) (hpz : PlainZerosZk M sys hdr V)
    (htwo : ∀ i : Fin (activeIndices hdr.active).length,
      hdr.logDegrees.getD i.val 0 ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∃ t, StageOneTablesZk M sys ι hdr V t ∧ FixedTablesZk sys T hdr t := by
  obtain ⟨t, ht, hP⟩ := exists_stageOneTablesZk hφ hι hbase hpz htwo
    (fun i j => (sys.preprocessedIndices.getD (activeIndices hdr.active)[i] none).isSome ∧
      j < (sys.circuits.getD (activeIndices hdr.active)[i] default).preprocessedWidth)
    (fun i r j => ((fixedRows T (activeIndices hdr.active)[i]).getD r #[]).getD j 0)
    (fun i r hr j hj => by
      obtain ⟨hs, hjw⟩ := hj
      have hp := getElem_mem_zipIdx (activeIndices hdr.active) i
      have hk := fixedLog_eq_of_mem_zipIdxZk hT hheights hp hs
      have hlog : fixedLog T (activeIndices hdr.active)[i] ≤ TwoAdicOps.twoAdicity (F := F) := by
        rw [hk]; exact htwo i
      have hval := eval_fixedInterp M T (activeIndices hdr.active)[i] j hlog
        (by rw [hk]; exact hr)
      rw [hk] at hval
      show (V i (Fin.castLE (w1_le_w12 _) j)).eval _ = _
      rw [hfix i hs (Fin.castLE (w1_le_w12 _) j) hjw]
      exact hval)
  exact ⟨t, ht, fun i hs r hr j hj => hP i r hr j ⟨hs, hj⟩⟩

/-- **For plain zeros, the statement with the sender bound and base-field tuples gives the plain
statement with base-field tables**, for a preamble within the bounds and a system whose trace
heights are within the two-adic subgroup. -/
theorem OneShardStatementHoldsFieldLiftBaseZk.plainBase {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {M : StarkModel F EF K} {sys : System F D} {R : Type} [CommRing R] {ι : F → R}
    {φ : R →+* K} (hφ : Function.Injective φ) (hι : ∀ a, φ (ι a) = M.base.toModel a)
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsFieldLiftBaseZk M sys B pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hpre : PreOk sys B.toBounds pre)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F)) :
    OneShardStatementHoldsFieldPlainBaseZk M sys ι B pre := by
  obtain ⟨hdr, hhdr, V, hw, hb⟩ := h
  obtain ⟨-, ⟨β, γ, acc0, accs, hz⟩, -, -⟩ := id hw
  have hpz := plainZerosZk_of_zerosZk hplainC hz
  have hok : HeaderOk sys B.toBounds hdr := hpre.header hdr (by rw [hhdr]; simp)
  obtain ⟨t, ht, -⟩ := exists_stageOneTablesZk hφ hι hb hpz
    (fun i => (hok.logDegree_le _).trans htwo) (fun _ _ => False) (fun _ _ _ => 0)
    (fun _ _ _ _ hf => hf.elim)
  exact ⟨hdr, hhdr, V, t, hpz, hw, ht⟩

/-- **For plain zeros, the integer statement with base-field tuples gives the plain integer
statement with base-field tables.** -/
theorem OneShardStatementHoldsIntBaseZk.plainBase {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {M : StarkModel F EF K} {sys : System F D} {R : Type} [CommRing R] {ι : F → R}
    {φ : R →+* K} (hφ : Function.Injective φ) (hι : ∀ a, φ (ι a) = M.base.toModel a)
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsIntBaseZk M sys B pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hpre : PreOk sys B.toBounds pre)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F)) :
    OneShardStatementHoldsIntPlainBaseZk M sys ι B pre := by
  obtain ⟨hdr, hhdr, V, hw, hb⟩ := h
  obtain ⟨-, ⟨β, γ, acc0, accs, hz⟩, -⟩ := id hw
  have hpz := plainZerosZk_of_zerosZk hplainC hz
  have hok : HeaderOk sys B.toBounds hdr := hpre.header hdr (by rw [hhdr]; simp)
  obtain ⟨t, ht, -⟩ := exists_stageOneTablesZk hφ hι hb hpz
    (fun i => (hok.logDegree_le _).trans htwo) (fun _ _ => False) (fun _ _ _ => 0)
    (fun _ _ _ _ hf => hf.elim)
  exact ⟨hdr, hhdr, V, t, hpz, hw, ht⟩

/-- **For plain zeros, the statement of a generated key with the sender bound and base-field
tuples gives the plain statement with base-field tables**, for a preamble within the bounds whose
active circuits have the heights of their fixed traces, and a system whose trace heights are
within the two-adic subgroup. -/
theorem OneShardStatementHoldsFieldLiftFixedBaseZk.plainBase {F EF D K : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {M : StarkModel F EF K} {sys : System F D} {R : Type} [CommRing R]
    {ι : F → R} {φ : R →+* K} (hφ : Function.Injective φ)
    (hι : ∀ a, φ (ι a) = M.base.toModel a) {T : FixedTrace F} {B : BatchBounds}
    {pre : BatchPreamble F D} (h : OneShardStatementHoldsFieldLiftFixedBaseZk M sys T B pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOkZk sys T = true)
    (hpre : PreOk sys B.toBounds pre)
    (hheights : ∀ hdr ∈ pre.headers, ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F)) :
    OneShardStatementHoldsFieldPlainFixedBaseZk M sys T ι B pre := by
  obtain ⟨hdr, hhdr, V, hfix, hw, hb⟩ := h
  obtain ⟨-, ⟨β, γ, acc0, accs, hz⟩, -, -⟩ := id hw
  have hpz := plainZerosZk_of_zerosZk hplainC hz
  have hmem : hdr ∈ pre.headers := by rw [hhdr]; simp
  have hok : HeaderOk sys B.toBounds hdr := hpre.header hdr hmem
  obtain ⟨t, ht, htf⟩ := exists_stageOneTablesFixedZk hφ hι hT (hheights hdr hmem) hfix hb hpz
    (fun i => (hok.logDegree_le _).trans htwo)
  exact ⟨hdr, hhdr, V, t, hfix, hpz, hw, ht, htf⟩

/-- **For plain zeros, the integer statement of a generated key with base-field tuples gives the
plain integer statement with base-field tables.** -/
theorem OneShardStatementHoldsIntFixedBaseZk.plainBase {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {M : StarkModel F EF K} {sys : System F D} {R : Type} [CommRing R]
    {ι : F → R} {φ : R →+* K} (hφ : Function.Injective φ)
    (hι : ∀ a, φ (ι a) = M.base.toModel a) {T : FixedTrace F} {B : BatchBounds}
    {pre : BatchPreamble F D} (h : OneShardStatementHoldsIntFixedBaseZk M sys T B pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOkZk sys T = true)
    (hpre : PreOk sys B.toBounds pre)
    (hheights : ∀ hdr ∈ pre.headers, ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F)) :
    OneShardStatementHoldsIntPlainFixedBaseZk M sys T ι B pre := by
  obtain ⟨hdr, hhdr, V, hfix, hw, hb⟩ := h
  obtain ⟨-, ⟨β, γ, acc0, accs, hz⟩, -⟩ := id hw
  have hpz := plainZerosZk_of_zerosZk hplainC hz
  have hmem : hdr ∈ pre.headers := by rw [hhdr]; simp
  have hok : HeaderOk sys B.toBounds hdr := hpre.header hdr hmem
  obtain ⟨t, ht, htf⟩ := exists_stageOneTablesFixedZk hφ hι hT (hheights hdr hmem) hfix hb hpz
    (fun i => (hok.logDegree_le _).trans htwo)
  exact ⟨hdr, hhdr, V, t, hfix, hpz, hw, ht, htf⟩

end Derive

end Cryptix.CertiFRI.Exec.Stark
