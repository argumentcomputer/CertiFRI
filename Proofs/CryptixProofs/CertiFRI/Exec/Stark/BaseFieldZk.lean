import CryptixProofs.CertiFRI.Exec.Stark.StatementFieldZk
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessSingleZk

/-!
# Base-field traces of a one-shard hiding batch

Every committed matrix of a hiding proof is a matrix of base-field entries, and the verifier
reads a committed row only when all its entries are in the base field (`StarkModel.baseRows`), so
every committed word of the hiding ball (`circWordZk`) takes base values. A hiding proof commits
to every column at twice the height of its trace: the coordinates of a tuple of the shard-wide
hiding ball have degree at most `2 ^ (k + 1)` and agree with the committed words at the points
`shift · a ^ 2 ^ gap`, `a` in a set `A` of the top subgroup holding a fraction `θ` of it. The
pullback `P (shift · X ^ 2 ^ gap)` of a coordinate `P` has degree at most `2 ^ (H - lb)`, takes
base values at the points of `A`, which are base points, and `A` has more than `2 ^ (H - lb)`
points when `1 < θ · 2 ^ lb`; so the pullback is the Lagrange interpolant of base values at base
points and has base-field coefficients, and so has `P`: the coefficient `n · 2 ^ gap` of the
pullback is `P.coeff n · shift ^ n`, with `shift` a nonzero base element.

In particular every coordinate takes base values at every base point, so the trace columns are
Goldilocks-valued on the trace domain (`TupleBaseZk.eval_gen_pow`).

## Main definitions

* `TupleBaseZk`: every coordinate of a one-shard tuple has base-field coefficients.
* `OneShardStatementHoldsFieldLiftBaseZk`, `OneShardStatementHoldsIntBaseZk`: the statements of
  `Exec/Stark/StatementFieldZk.lean` with base-field tuples.

## Main results

* `inShardBallZk_coeff_mem_base`: every coordinate of every tuple of the shard-wide hiding ball,
  under base-field rows, has base-field coefficients, when `1 < θ · 2 ^ lb` and the first domain
  of the hiding shape exists in the field.
* `oneShardStatementHoldsFieldLiftBaseZk_of_not_violates`,
  `oneShardStatementHoldsFieldLiftBaseZk_of_not_singleViolates`: a one-shard hiding batch, or a
  hiding single proof, that the ideal conclusion does not reject and whose preamble is within the
  bounds satisfies the statement with base-field tuples.
* `OneShardStatementHoldsFieldLiftBaseZk.toInt`: with the channel checks, the integer statement
  with base-field tuples.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.MerkleRO Polynomial

/-! ## Interpolation in a subfield -/

/-- A polynomial of degree below the number of points of a set, whose points are in a subfield
and whose values at them are in the subfield, has its coefficients in the subfield: it is the
Lagrange interpolant of its values. -/
theorem coeff_mem_subfield_of_eval_memZk {K : Type} [Field K] [DecidableEq K] (L : Subfield K)
    {P : K[X]} {s : Finset K} (hdeg : P.degree < s.card) (hs : ∀ x ∈ s, x ∈ L)
    (hP : ∀ x ∈ s, P.eval x ∈ L) (n : ℕ) : P.coeff n ∈ L := by
  have hC : ∀ {a : K}, a ∈ L → C a ∈ lifts L.subtype := fun ha => C'_mem_lifts ⟨⟨_, ha⟩, rfl⟩
  have hlift : P ∈ lifts L.subtype := by
    rw [Lagrange.eq_interpolate (v := id) (Set.injOn_id _) hdeg, Lagrange.interpolate_apply]
    refine Subsemiring.sum_mem _ fun i hi => Subsemiring.mul_mem _ (hC (hP i hi)) ?_
    rw [Lagrange.basis]
    refine Subsemiring.prod_mem _ fun j hj => ?_
    have hj' := hs j (Finset.mem_of_mem_erase hj)
    rw [Lagrange.basisDivisor]
    refine Subsemiring.mul_mem _ (hC (L.inv_mem (L.sub_mem (hs i hi) hj'))) ?_
    rw [lifts_iff_liftsRing]
    exact Subring.sub_mem _ ((lifts_iff_liftsRing _ _).mp (X_mem_lifts _))
      ((lifts_iff_liftsRing _ _).mp (hC hj'))
  obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts P).mp hlift n
  rw [← ha]
  exact a.2

/-- A polynomial with coefficients in a subfield takes values in the subfield at its points. -/
theorem eval_mem_subfield_of_coeff_memZk {K : Type} [Field K] (L : Subfield K) {P : K[X]}
    (hP : ∀ n, P.coeff n ∈ L) {x : K} (hx : x ∈ L) : P.eval x ∈ L := by
  rw [eval_eq_sum_range]
  exact sum_mem fun n _ => L.mul_mem (hP n) (L.pow_mem hx n)

/-- **The coefficients of a polynomial from those of a pullback.** If `P (s · X ^ m)`, `m > 0`,
has coefficients in a subfield and `s` is a nonzero element of the subfield, then so has `P`:
the coefficient `n · m` of the pullback is `P.coeff n · s ^ n`. -/
theorem coeff_mem_of_comp_C_mul_X_pow {K : Type} [Field K] (L : Subfield K) {P : K[X]} {s : K}
    (hsL : s ∈ L) (hs0 : s ≠ 0) {m : ℕ} (hm : 0 < m)
    (h : ∀ n, (P.comp (C s * X ^ m)).coeff n ∈ L) (n : ℕ) : P.coeff n ∈ L := by
  have e : P.comp (C s * X ^ m) = expand K m (P.comp (C s * X)) := by
    rw [expand_eq_comp_X_pow, comp_assoc, mul_comp, C_comp, X_comp]
  have h1 : (P.comp (C s * X ^ m)).coeff (n * m) = P.coeff n * s ^ n := by
    rw [e, coeff_expand_mul hm, comp_C_mul_X_coeff]
  have h2 : P.coeff n = (P.comp (C s * X ^ m)).coeff (n * m) * (s ^ n)⁻¹ := by
    rw [h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs0), mul_one]
  rw [h2]
  exact L.mul_mem (h _) (L.inv_mem (L.pow_mem hsL _))

/-! ## Base-valued committed words -/

section Words

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

/-- An entry of a row of `baseRows` is in the base field. -/
theorem entry_baseRows_memZk (M : StarkModel F EF K) (com : Compiled.Committed K D) (root : D)
    (dims : Array Dimensions) (mi i col : ℕ) :
    Compiled.entry (M.baseRows com root dims mi i) col ∈ baseField M := by
  have hall : ∀ x ∈ ((M.baseRows com root dims mi i).getD #[]).toList, x ∈ baseField M := by
    unfold StarkModel.baseRows
    cases com root dims mi i with
    | none =>
      intro x hx
      simp at hx
    | some row =>
      rw [Option.bind_some]
      split_ifs with hrow
      · exact hrow
      · intro x hx
        simp at hx
  rw [Compiled.entry, Array.getD_eq_getD_getElem?]
  cases hx : ((M.baseRows com root dims mi i).getD #[])[col]? with
  | none => exact (baseField M).zero_mem
  | some x => exact hall x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx))

/-- The word of a column of base-field rows takes its values in the base field. -/
theorem colWord_baseRows_memZk [DecidableEq K] (M : StarkModel F EF K)
    (com : Compiled.Committed K D) (root : D) (dims : Array Dimensions) (mi col h : ℕ) (x : K) :
    M.colWord (M.baseRows com) root dims mi col h x ∈ baseField M := by
  unfold StarkModel.colWord Compiled.ofIndexed
  split
  · exact entry_baseRows_memZk M com root dims mi _ col
  · exact (baseField M).zero_mem

/-- **Every committed word of a hiding proof is base-valued**: under the base-field rows of any
commitment, the word of every coordinate (fixed, main, stage-2 and quotient) of every active
circuit takes values in the base field, at every point. -/
theorem circWordZk_baseRows_mem [DecidableEq K] [Inhabited D] (M : StarkModel F EF K)
    (sys : System F D) (prm : HidingParams) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (p : ℕ × ℕ) (i : ℕ) (x : K) :
    circWordZk M sys prm (M.baseRows com) active logDegrees stage1 stage2 quot p i x ∈
      baseField M := by
  unfold circWordZk
  split_ifs
  · cases sys.preprocessedCommit with
    | none => exact (baseField M).zero_mem
    | some root => exact colWord_baseRows_memZk M com _ _ _ _ _ x
  · exact colWord_baseRows_memZk M com _ _ _ _ _ x
  · exact colWord_baseRows_memZk M com _ _ _ _ _ x
  · exact colWord_baseRows_memZk M com _ _ _ _ _ x

/-- The points of the subgroups of the model are base points. -/
theorem mem_baseField_of_mem_subgroupZk [DecidableEq K] (M : StarkModel F EF K) {h : ℕ} {a : K}
    (ha : a ∈ M.subgroup h) : a ∈ baseField M := by
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp ha
  exact (baseField M).pow_mem ((baseField M).pow_mem (Set.mem_range_self _) _) _

end Words

/-! ## The hiding ball around base-valued words -/

/-- **Every tuple of the shard-wide hiding ball has base-field coefficients**, on every
coordinate, for the base-field rows of any commitment, when the first domain of the hiding shape
exists in the field and `1 < θ · 2 ^ lb`. -/
theorem inShardBallZk_coeff_mem_base {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] {M : StarkModel F EF K}
    {sys : System F D} {prm : HidingParams} {com : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ} {W : Circuit F → ℕ}
    {U : ShardTuple sys active W K}
    (hU : InShardBallZk M sys prm (M.baseRows com) active logDegrees stage1 stage2 quot θ W U)
    (htwo : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup) (i : Fin (activeIndices active).length)
    (j : Fin (W (sys.circuits.getD (activeIndices active)[i] default))) (n : ℕ) :
    (U i j).coeff n ∈ Set.range M.base.toModel := by
  have hp := getElem_mem_zipIdx (activeIndices active) i
  obtain ⟨hdeg, A, hAsub, hcard, hagree⟩ := hU
  set lb := sys.fri.logBlowup with hlb
  set H := logMaxHeight lb (hidingShape sys M.extData.d prm active logDegrees) with hHdef
  set k := logDegrees.getD i.val 0 with hkdef
  have hkH : k + 1 + lb ≤ H :=
    height_le_logMaxHeight_of_memZk (prm := prm) (d := M.extData.d) hp
  set gap := H - (k + 1 + lb) with hgap
  have hsum : k + 1 + gap = H - lb := by omega
  rw [M.card_subgroup htwo] at hcard
  have hAcard : 2 ^ (H - lb) + 1 ≤ A.card := by
    have h1 : ((2 ^ (H - lb) : ℕ) : ℝ) < A.card := by
      have h2 : ((2 : ℝ) ^ H) = (2 : ℝ) ^ (H - lb) * 2 ^ lb := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : lb ≤ H)]
      push_cast at hcard ⊢
      rw [h2] at hcard
      have h3 : (2 : ℝ) ^ (H - lb) < θ * ((2 : ℝ) ^ (H - lb) * 2 ^ lb) := by
        have hpos : (0 : ℝ) < 2 ^ (H - lb) := by positivity
        nlinarith
      linarith
    exact_mod_cast h1
  have hsh : M.shift ∈ baseField M := Set.mem_range_self _
  have hQ : ∀ m, ((U i j).comp (C M.shift * X ^ 2 ^ gap)).coeff m ∈ baseField M := by
    intro m
    refine coeff_mem_subfield_of_eval_memZk (baseField M) (s := A) ?_
      (fun a ha => mem_baseField_of_mem_subgroupZk M (hAsub ha)) (fun a ha => ?_) m
    · calc ((U i j).comp (C M.shift * X ^ 2 ^ gap)).degree
          < (2 ^ (k + 1 + gap) + 1 : ℕ) := degree_comp_C_mul_X_pow_lt (hdeg i j)
        _ ≤ (A.card : WithBot ℕ) := by rw [hsum]; exact_mod_cast hAcard
    · have h : circWordZk M sys prm (M.baseRows com) active logDegrees stage1 stage2 quot
          ((activeIndices active)[i], i.val) j (M.shift * a ^ 2 ^ gap) =
          (U i j).eval (M.shift * a ^ 2 ^ gap) := hagree a ha i j
      rw [eval_comp, eval_mul, eval_C, eval_pow, eval_X, ← h]
      exact circWordZk_baseRows_mem M sys prm com active logDegrees stage1 stage2 quot _ _ _
  exact mem_baseField.mp (coeff_mem_of_comp_C_mul_X_pow (baseField M) hsh M.shift_ne
    (Nat.two_pow_pos gap) hQ n)

/-! ## The statements -/

section Defs

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] (M : StarkModel F EF K) (sys : System F D)

/-- **Every coordinate of a one-shard tuple has base-field coefficients.** -/
def TupleBaseZk {active : Array Bool} (V : ShardTuple sys active w12 K) : Prop :=
  ∀ i j n, (V i j).coeff n ∈ Set.range M.base.toModel

/-- **The statement of a one-shard hiding batch with lookup balance in the field, the sender
bound and base-field tuples**: `OneShardStatementHoldsFieldLiftZk` with a tuple of base-field
coefficients. -/
def OneShardStatementHoldsFieldLiftBaseZk (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ V : ShardTuple sys hdr.active w12 K, FieldWitnessZk M sys B pre hdr V ∧ TupleBaseZk M sys V

/-- **The statement of a one-shard hiding batch with integer lookup balance and base-field
tuples**: `OneShardStatementHoldsIntZk` with a tuple of base-field coefficients. -/
def OneShardStatementHoldsIntBaseZk (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ V : ShardTuple sys hdr.active w12 K, IntWitnessZk M sys B pre hdr V ∧ TupleBaseZk M sys V

end Defs

/-- **The trace columns of a base-field tuple are base-valued on the trace domain**, and at every
base point. -/
theorem TupleBaseZk.eval_mem {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [Inhabited D] {M : StarkModel F EF K} {sys : System F D}
    {active : Array Bool} {V : ShardTuple sys active w12 K} (h : TupleBaseZk M sys V)
    (i : Fin (activeIndices active).length)
    (j : Fin (w12 (sys.circuits.getD (activeIndices active)[i] default))) {x : K}
    (hx : x ∈ Set.range M.base.toModel) : (V i j).eval x ∈ Set.range M.base.toModel :=
  mem_baseField.mp (eval_mem_subfield_of_coeff_memZk (baseField M)
    (fun n => mem_baseField.mpr (h i j n)) (mem_baseField.mpr hx))

/-- **On the trace domain**: the value of every coordinate on row `r` of a trace of `2 ^ k` rows,
at `gen k ^ r`, is a base-field element. -/
theorem TupleBaseZk.eval_gen_pow {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [Inhabited D] {M : StarkModel F EF K} {sys : System F D}
    {active : Array Bool} {V : ShardTuple sys active w12 K} (h : TupleBaseZk M sys V)
    (i : Fin (activeIndices active).length)
    (j : Fin (w12 (sys.circuits.getD (activeIndices active)[i] default))) (k r : ℕ) :
    (V i j).eval (M.gen k ^ r) ∈ Set.range M.base.toModel :=
  h.eval_mem i j (mem_baseField.mp ((baseField M).pow_mem (Set.mem_range_self _) r))

/-- **With the channel checks, the field statement with base-field tuples gives the integer
statement with base-field tuples.** -/
theorem OneShardStatementHoldsFieldLiftBaseZk.toInt {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] {char : ℕ}
    [CharP K char] {M : StarkModel F EF K} {sys : System F D} {B : BatchBounds}
    {pre : BatchPreamble F D} (h : OneShardStatementHoldsFieldLiftBaseZk M sys B pre)
    (hkey : oneShardBalanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    OneShardStatementHoldsIntBaseZk M sys B pre :=
  let ⟨hdr, hhdr, V, hw, hb⟩ := h
  ⟨hdr, hhdr, V, hw.toInt hhdr hkey hstmt, hb⟩

/-- Without the base-field tuples, the statement with the sender bound. -/
theorem OneShardStatementHoldsFieldLiftBaseZk.toLift {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {M : StarkModel F EF K} {sys : System F D} {B : BatchBounds} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsFieldLiftBaseZk M sys B pre) :
    OneShardStatementHoldsFieldLiftZk M sys B pre :=
  let ⟨hdr, hhdr, V, hw, _⟩ := h
  ⟨hdr, hhdr, V, hw⟩

/-! ## The statement from the ideal conclusion -/

/-- **A one-shard hiding batch that the ideal conclusion does not reject satisfies the statement
with base-field tuples**, for a preamble within the bounds `B`, with the single header `hdr` and
the proof `proof` in position `0`, the first domain of the hiding shape of a header within the
bounds in the field (`htwo`), and `1 < θ · 2 ^ lb`. -/
theorem oneShardStatementHoldsFieldLiftBaseZk_of_not_violates {F EF D K S : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    [DecidableEq D] [DecidableEq F] [DecidableEq EF] {s₀ : D} {M : StarkModel F EF K}
    {sys : System F D} {prm : HidingParams} {θ : ℝ} {sw : ℕ} {fslots slots width : ℕ}
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x} {a : BAttemptPrunedZk F EF D S}
    {B : BatchBounds} {hdr : ShardHeader F D}
    {proof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))}
    (hhdr : a.preamble.headers = #[hdr]) (hproof : a.proofs[0]? = some proof)
    (hpre : PreOk sys B.toBounds a.preamble) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup)
    (h : ¬ BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ M sys prm θ sw l f a) :
    OneShardStatementHoldsFieldLiftBaseZk M sys B a.preamble := by
  have hh0 : a.preamble.headers[0]? = some hdr := by
    rw [hhdr]
    simp
  have hs : SingleShardSoundJZk M sys prm θ (tupleOkZk M sys prm θ)
      (M.baseRows (unsaltCom sw (spongeCommittedRow l))) a.preamble hdr proof
      (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
      (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2 := by
    by_contra hns
    exact h ⟨hdr, proof, hh0, hproof, trivial, hns⟩
  obtain ⟨V, hball, hok, hbal⟩ := hs
  have hok' : HeaderOk sys B.toBounds hdr := hpre.header hdr (by rw [hhdr]; simp)
  have htwoH := (logMaxHeight_hidingShape_le_of_headerOk hheightOk hok' M.extData.d prm).trans htwo
  have hzero : ZerosZk M sys hdr V
      (viewOfProofZk M hdr proof (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
        (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2).β
      (viewOfProofZk M hdr proof (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
        (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2).γ
      (M.ext.toModel (viewOfProofZk M hdr proof (batchLookupZk M sys (spongeToFS s₀ f)
        a.preamble).1 (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2).acc0)
      ((viewOfProofZk M hdr proof (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
        (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2).accs.map M.ext.toModel) :=
    fun i r hr z hz => zeros_of_tupleOkZk hok i hr hz
  exact ⟨hdr, hhdr, V, ⟨hball.1, ⟨_, _, _, _, hzero⟩, senderBound_of_zerosZk hpre hhdr hzero,
    hbal⟩, fun i j n => inShardBallZk_coeff_mem_base hball htwoH hθ i j n⟩

/-- **A hiding single proof that the ideal conclusion does not reject satisfies the statement
with base-field tuples**, for a preamble within the bounds `B`, the first domain of the hiding
shape of a header within the bounds in the field, and `1 < θ · 2 ^ lb`. -/
theorem oneShardStatementHoldsFieldLiftBaseZk_of_not_singleViolates {F EF D K S : Type}
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
    [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] {s₀ : D}
    {M : StarkModel F EF K} {sys : System F D} {prm : HidingParams} {θ : ℝ} {sw : ℕ}
    {fslots slots width : ℕ} {l : Log (STAnsSponge F EF D K fslots slots width)}
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x} {a : SAttemptPrunedZk F EF D S}
    {B : BatchBounds} (hpre : PreOk sys B.toBounds a.preamble) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup)
    (h : ¬ SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ M sys prm θ sw l f a) :
    OneShardStatementHoldsFieldLiftBaseZk M sys B a.preamble := by
  have hs : SingleShardSoundJZk M sys prm θ (tupleOkZk M sys prm θ)
      (M.baseRows (unsaltCom sw (spongeCommittedRow l))) a.preamble (singleHeaderZk a) a.proof
      (singleLookupZk M sys (spongeToFS s₀ f) a).1
      (singleLookupZk M sys (spongeToFS s₀ f) a).2 := by
    by_contra hns
    exact h ⟨trivial, hns⟩
  obtain ⟨V, hball, hok, hbal⟩ := hs
  have hhdr : a.preamble.headers = #[singleHeaderZk a] := rfl
  have hok' : HeaderOk sys B.toBounds (singleHeaderZk a) :=
    hpre.header (singleHeaderZk a) (by rw [hhdr]; simp)
  have htwoH := (logMaxHeight_hidingShape_le_of_headerOk hheightOk hok' M.extData.d prm).trans htwo
  have hzero : ZerosZk M sys (singleHeaderZk a) V
      (viewOfProofZk M (singleHeaderZk a) a.proof (singleLookupZk M sys (spongeToFS s₀ f) a).1
        (singleLookupZk M sys (spongeToFS s₀ f) a).2).β
      (viewOfProofZk M (singleHeaderZk a) a.proof (singleLookupZk M sys (spongeToFS s₀ f) a).1
        (singleLookupZk M sys (spongeToFS s₀ f) a).2).γ
      (M.ext.toModel (viewOfProofZk M (singleHeaderZk a) a.proof
        (singleLookupZk M sys (spongeToFS s₀ f) a).1
        (singleLookupZk M sys (spongeToFS s₀ f) a).2).acc0)
      ((viewOfProofZk M (singleHeaderZk a) a.proof (singleLookupZk M sys (spongeToFS s₀ f) a).1
        (singleLookupZk M sys (spongeToFS s₀ f) a).2).accs.map M.ext.toModel) :=
    fun i r hr z hz => zeros_of_tupleOkZk hok i hr hz
  exact ⟨singleHeaderZk a, hhdr, V, ⟨hball.1, ⟨_, _, _, _, hzero⟩,
    senderBound_of_zerosZk hpre hhdr hzero, hbal⟩,
    fun i j n => inShardBallZk_coeff_mem_base hball htwoH hθ i j n⟩

end Cryptix.CertiFRI.Exec.Stark
