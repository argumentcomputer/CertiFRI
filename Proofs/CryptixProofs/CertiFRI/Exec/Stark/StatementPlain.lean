import Cryptix.CertiFRI.Stark.ConstraintsPlain
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixed

/-!
# The statement of a batch with constraints enforced on every row

`BatchStatementHolds` (`Exec/Stark/SoundnessPinnedFixed.lean`) asks for lookup challenges `β`,
`γ` and accumulators for which every constraint value of every active circuit vanishes on every
row. A zero of a graph that reads the lookup trace or a public value (a coordinate of `β`, `γ`
or of an accumulator) is then only satisfied for some challenges, not for all of them.

For a key whose zeros are plain (`Admissible.constraintsPlainOk`) the zeros depend on the fixed
and main columns alone, and the statement implies `BatchStatementHoldsPlain`: there is one tuple
of fixed and main columns per pair (shard, active circuit), with the degree and fixed-column
conditions and the integer lookup balance of `BatchStatementHolds`, on which every zero of every
graph vanishes on every row of its trace domain, evaluated without lookup trace, public values
or challenges. When the trace height of every active circuit with a fixed trace is the height of
that fixed trace, as the verifier checks (`shapeOk`), the fixed coordinates of the tuple take on
row `r` the entries of row `r` of the fixed trace.

## Rows

Row `r` of a trace of height `n = 2 ^ k` is the point `g ^ r` of the trace domain, `g` the
generator of order `n`. A graph is evaluated on a row (`pointRow`) on the values of the columns
at `g ^ r` and at `g ^ r * g = g ^ (r + 1)`; since `g ^ n = 1`, the next row of the last row is
row `0`: rows are cyclic. The row selectors are the unnormalised ones of Plonky3:

* `isFirstRow` is `∑_{i < n} x ^ i`, which is `n` on row `0` and `0` on the other rows
  (`selector_first_pow`);
* `isLastRow` is `g * ∑_{i < n} (g x) ^ i`, which is `n * g` on row `n - 1` and `0` on the other
  rows (`selector_last_pow`);
* `isTransition` is `x - g⁻¹`, which is `0` on row `n - 1` only.

## Contents

* `Admissible.circuitZerosPlainOk_sound`, `Admissible.constraintsPlainOk_sound`,
  `Admissible.constraintsPlainOk_sound_getD`: the executable check gives `Circuit.ZerosPlain`
  for every circuit of the system, and for every index (the default circuit has no zeros).
* `heights_of_verifyBatchPinned`: an accepted pinned batch gives every active circuit with a
  fixed trace the height of its fixed trace, for any hasher and challenger.
* `eval_fixedInterp`: the interpolant of a fixed column takes the entries of the column on the
  rows of its trace domain.
* `BatchStatementHoldsPlain`: the statement with stage-1 tuples, fixed coordinates equal to the
  fixed traces on every row, and every zero vanishing on every row.
* `BatchStatementHolds.plain`: `BatchStatementHolds` implies `BatchStatementHoldsPlain` when
  the zeros are plain and the heights of the fixed traces are those of the active circuits.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

/-! ## The executable check -/

section Checks

variable {F D : Type}

/-- A circuit that passes `circuitZerosPlainOk` has plain zeros. -/
theorem _root_.Cryptix.CertiFRI.Stark.Admissible.circuitZerosPlainOk_sound {c : Circuit F}
    (h : Admissible.circuitZerosPlainOk c = true) : c.ZerosPlain := by
  obtain ⟨k, -, hnodes, hzeros⟩ := Admissible.circuitZerosPlainOk_spec h
  exact ⟨k, fun i hi node hget =>
    (Admissible.nodeIsPlain_iff node).mp (hnodes i hi node hget), hzeros⟩

/-- **The zeros of every circuit are plain** for a system that passes
`constraintsPlainOk`. -/
theorem _root_.Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk_sound {sys : System F D}
    (h : Admissible.constraintsPlainOk sys = true) : ∀ c ∈ sys.circuits, c.ZerosPlain :=
  fun c hc => Admissible.circuitZerosPlainOk_sound (Admissible.constraintsPlainOk_spec h c hc)

/-- The circuit at any index has plain zeros, for a system that passes `constraintsPlainOk`:
past the last circuit the default circuit has no zeros. -/
theorem _root_.Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk_sound_getD {sys : System F D}
    (h : Admissible.constraintsPlainOk sys = true) (ci : ℕ) :
    (sys.circuits.getD ci default).ZerosPlain := by
  by_cases hci : ci < sys.circuits.size
  · refine Admissible.constraintsPlainOk_sound h _ ?_
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci, Option.getD_some]
    exact Array.getElem_mem _
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun z hz => absurd hz (Array.not_mem_empty z)⟩

end Checks

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## The heights of an accepted batch -/

omit [Field K] [DecidableEq K] in
/-- `heights_of_verifyBatchPinned`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem heights_of_verifyBatchPinnedWith {qlog : Circuit F → ℕ}
    {σ : Type} [BEq D] [Inhabited D] {multiArity : Bool}
    {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ}
    {sys : System F D} {pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (hacc : verifyBatchPinnedWith qlog multiArity inputMmcs friMmcs chal init sys pb = true) :
    ∀ q ∈ shardPairs pb.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  intro q hq
  obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
  obtain ⟨i, hh⟩ := Array.mem_iff_getElem?.mp hhdr
  simp only [verifyBatchPinnedWith, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc
  obtain ⟨⟨⟨-, hszb⟩, -⟩, ⟨-, hall⟩, -⟩ := hacc
  have hsz : pb.batch.preamble.headers.size = pb.batch.proofs.size := beq_iff_eq.mp hszb
  have hi : i < pb.batch.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
  have h := hall ((q.2.1, pb.batch.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, Array.getElem?_eq_getElem hi⟩)
  simp only [shardOkPinnedWith, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hshape, hactive⟩, -⟩, hlogs⟩, -⟩ := h
  rw [hactive] at hp
  rw [hlogs]
  simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true] at hshape
  exact (hshape.2 _ hp).1.1.1.1.2

omit [Field K] [DecidableEq K] in
/-- **Every active circuit of every header of an accepted pinned batch has the height of its
fixed trace**, if it has one (`shapeOk`), whatever the commitment schemes and the challenger. -/
theorem heights_of_verifyBatchPinned {σ : Type} [BEq D] [Inhabited D] {multiArity : Bool}
    {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ}
    {sys : System F D} {pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (hacc : verifyBatchPinned multiArity inputMmcs friMmcs chal init sys pb = true) :
    ∀ q ∈ shardPairs pb.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
  heights_of_verifyBatchPinnedWith (qlog := Stark.quotientLog) (hacc := hacc)

/-! ## The rows of the fixed traces -/

omit [DecidableEq K] in
/-- **The interpolant of a fixed column takes the entries of the column**: on row `r` of the
trace domain of the fixed trace, at `M.gen (fixedLog T ci) ^ r`, its value is entry `col` of row
`r` of the fixed trace of circuit `ci`, for a height that exists in the field. -/
theorem eval_fixedInterp (M : StarkModel F EF K) (T : FixedTrace F) (ci col : ℕ) {r : ℕ}
    (hh : fixedLog T ci ≤ TwoAdicOps.twoAdicity (F := F)) (hr : r < 2 ^ fixedLog T ci) :
    (fixedInterp M T ci col).eval (M.gen (fixedLog T ci) ^ r) = fixedVal M T ci r col := by
  unfold fixedInterp
  exact Lagrange.eval_interpolate_at_node _
    (fun a ha b hb hab => (M.generator _ hh).pow_inj
      (Finset.mem_coe.mp ha |> Finset.mem_range.mp)
      (Finset.mem_coe.mp hb |> Finset.mem_range.mp) hab)
    (Finset.mem_range.mpr hr)

/-! ## The statement -/

section Defs

variable (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- **The statement of a batch for a key generated from the fixed traces `T`, with every
constraint enforced on every row.** There is one tuple of polynomials `w h p` for every pair of
the preamble, made of the shard at position `h` and an active circuit `p = (ci, pos)` of its
header, with one coordinate per fixed and main column of the circuit (fixed columns first), such
that, with `k = logDegrees[pos]` the log trace height of the pair in its header and `g` the
generator of order `2 ^ k`:

* every coordinate has degree at most `2 ^ k`;
* for a circuit with a fixed trace, its fixed coordinates are the interpolants of the columns of
  its fixed trace in `T` (`fixedInterp M T ci i`), and on every row `r < 2 ^ k` the fixed
  coordinate `i` takes at `g ^ r` the entry `i` of row `r` of the fixed trace (`fixedVal`);
* on every row `r < 2 ^ k` of every pair, every zero of the graph of the circuit vanishes when
  the graph is evaluated on rows `r` and `r + 1` (cyclically) of the fixed and main columns of
  the tuple, with the unnormalised row selectors of the trace domain, no lookup trace and no
  public values;
* there are integers `S` for the senders among the lookup messages of the batch (the claims of
  the headers, the messages of the batch, and the lookups of the circuits whose multiplicity the
  weight analysis bounds, `keyRecv`), lifting their multiplicities in `K`, of total absolute value
  at most `balanceWeight B sys`, and integers `R` for the table receivers, summing over the
  receivers of each message to, in `K`, the sum of their multiplicities; `S` and `R` carry
  exactly the messages of the batch, and they are balanced message by message over the integers:
  the multiset of the messages sent is that of the messages received. -/
def BatchStatementHoldsPlain (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w1 (sys.circuits.getD p.1 default)) → K[X],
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

end Defs

/-! ## From the existential statement -/

variable {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}

/-- **For plain zeros, the statement enforces every constraint on every row.** If the zeros of
every circuit read neither the lookup trace nor a public value (`constraintsPlainOk`), the fixed
traces pass the shape check, and every active circuit of the preamble has the height of its
fixed trace if it has one (`heights_of_verifyBatchPinned`), the statement with some lookup
challenges and accumulators implies the statement on the stage-1 projections of its tuples, in
which the fixed coordinates are the fixed traces on every row and every zero vanishes on every
row without challenges. -/
theorem BatchStatementHolds.plain {B : BatchBounds} {pre : BatchPreamble F D}
    (h : BatchStatementHolds M sys T B pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight) :
    BatchStatementHoldsPlain M sys T B pre := by
  obtain ⟨w, hdeg, hfix, ⟨β, γ, acc0, accs, hfail⟩, hbal⟩ := h
  refine ⟨fun h p => projTuple1 _ (w h p), fun q hq i => hdeg q hq _,
    fun q hq hs i hi => ⟨hfix q hq hs _ hi, fun r hr => ?_⟩, ?_, hbal⟩
  · -- The trace height is the height of the fixed trace.
    obtain ⟨-, hph, htwo, hrows⟩ := fixedTraceOk_spec hT hs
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
  -- The constraint value `i` of the row is the value of the zero `i`.
  have hval : (circRowVals M sys q.2.1.logDegrees β γ (acc0 q) (accs q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default)
        (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))
      (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r)).getD i 0 = 0 := by
    by_contra hne
    exact hfail q hq ⟨r, hr, i, hne⟩
  rw [circRowVals, getD_constraintVals_zero _ _ _ _ _ _ hi,
    Array.getD_eq_getD_getElem? (xs := (sys.circuits.getD q.2.2.1 default).graph.zeros),
    Array.getElem?_eq_getElem hi, Option.getD_some] at hval
  -- The zero is a plain node: it has the same value without lookup trace and publics.
  refine (getD_sweep_congr_of_plain _ _ k hnodes ?_ hzk).trans hval
  exact ⟨by simp only [pointRow, hpre], by simp only [pointRow, hpre],
    by simp only [pointRow, hmain], by simp only [pointRow, hmain], rfl, rfl, rfl⟩

end Cryptix.CertiFRI.Exec.Stark
