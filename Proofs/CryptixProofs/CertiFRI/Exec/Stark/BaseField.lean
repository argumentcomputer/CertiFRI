import CryptixProofs.CertiFRI.Exec.Stark.FixedKey
import CryptixProofs.CertiFRI.Exec.Stark.PinnedLink
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixed

/-!
# Base-field columns of the Johnson balls

The field `K` of the model is an extension of the base field `F` (the values of
`M.base.toModel`, the subfield `baseField M`). Every committed matrix of the STARK is a matrix of
base-field entries: the leaves of the input commitments are rows of `F`, and the verifier reads a
committed row only when all its entries are in the base field (`StarkModel.baseRows`). This
holds for all four batches of a shard:

* the fixed (preprocessed) trace and the main trace (the stage-1 commitment) are tables of `F`;
* the stage-2 (lookup) trace is committed as `d` base-field columns per extension-valued
  accumulator, `d` the degree of the extension: the extension value of accumulator `g` is
  `∑ k < d, basis k * col (g * d + k)`, and the constraints of the lookup argument read the
  columns `g * d + k` (`logupConstraintValues`);
* the quotient is committed as `quotientDegree * d` base-field columns in the same way.

So every coordinate of a tuple of a Johnson ball (`InBall`) is a polynomial that agrees with a
base-valued word on a set `B` of points of a coset of the base field. When `|B|` exceeds the
degree bound of the ball, that polynomial is the Lagrange interpolant of base values at base
points, and has base-field coefficients (`coeff_mem_base_of_agree`). The extension-valued
objects of the protocol are the challenges (`β`, `γ`, the out-of-domain point, the batching
challenges), the lookup accumulators as extension elements (the combinations above), and the
values at the out-of-domain point; none of them is a coordinate of a tuple.

The agreement condition: the ball of agreement `θ` on a coset of `2 ^ (k + lb)` points, with
degree bound `2 ^ k`, leaves at least `θ * 2 ^ (k + lb)` points, more than `2 ^ k` as soon as
`1 < θ * 2 ^ lb`, the condition that the rate `2 ^ (- lb)` is below `θ`. It holds in the Johnson
regime `2 ^ (- lb) < θ ^ 2` used by the soundness theorems, whatever the folding arity.

## Contents

* `coeff_mem_subfield_of_eval_mem`: a polynomial of degree below the number of points of a set
  of a subfield, taking values of the subfield there, has coefficients in the subfield.
* `circWord_baseRows_mem`: every committed word of every coordinate of a circuit takes values in
  the base field.
* `coeff_mem_base_of_agree`: **any polynomial of degree at most `2 ^ k` agreeing with a
  base-valued word on a fraction `θ` of the coset of `2 ^ (k + lb)` points, with
  `1 < θ * 2 ^ lb`, has base-field coefficients.**
* `inBall_coeff_mem_base`: every coordinate of every tuple of the Johnson ball of an active
  circuit has base-field coefficients.
* `eval_mem_base_of_coeff_mem`: such a polynomial takes base values at base points.
* `twoAdic_of_verifyBatchPinned`: an accepted pinned batch has every trace height, times the
  blowup, within the two-adic subgroup of the base field.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

/-! ## Interpolation in a subfield -/

section Subfield

variable {K : Type} [Field K] [DecidableEq K]

/-- A polynomial of degree below the number of points of a set, whose points are in a subfield
and whose values at them are in the subfield, has its coefficients in the subfield: it is the
Lagrange interpolant of its values. -/
theorem coeff_mem_subfield_of_eval_mem (L : Subfield K) {P : K[X]} {s : Finset K}
    (hdeg : P.degree < s.card) (hs : ∀ x ∈ s, x ∈ L) (hP : ∀ x ∈ s, P.eval x ∈ L) (n : ℕ) :
    P.coeff n ∈ L := by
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

omit [DecidableEq K] in
/-- A polynomial with coefficients in a subfield takes values in the subfield at its points. -/
theorem eval_mem_subfield_of_coeff_mem (L : Subfield K) {P : K[X]} (hP : ∀ n, P.coeff n ∈ L)
    {x : K} (hx : x ∈ L) : P.eval x ∈ L := by
  rw [eval_eq_sum_range]
  exact sum_mem fun n _ => L.mul_mem (hP n) (L.pow_mem hx n)

end Subfield

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## Base-valued committed words -/

section Words

variable (M : StarkModel F EF K)

/-- The points of a coset are in the base field. -/
theorem mem_baseField_of_mem_coset {h : ℕ} {x : K} (hx : x ∈ M.coset h) : x ∈ baseField M := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  exact (baseField M).mul_mem (Set.mem_range_self _)
    ((baseField M).pow_mem (Set.mem_range_self _) i)

omit [DecidableEq K] in
/-- An entry of a row of `baseRows` is in the base field. -/
theorem entry_baseRows_mem (com : Compiled.Committed K D) (root : D) (dims : Array Dimensions)
    (mi i col : ℕ) : Compiled.entry (M.baseRows com root dims mi i) col ∈ baseField M := by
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

/-- The word of a column of base-field rows takes its values in the base field, at every
point. -/
theorem colWord_baseRows_mem (com : Compiled.Committed K D) (root : D) (dims : Array Dimensions)
    (mi col h : ℕ) (x : K) : M.colWord (M.baseRows com) root dims mi col h x ∈ baseField M := by
  unfold StarkModel.colWord Compiled.ofIndexed
  split
  · exact entry_baseRows_mem M com root dims mi _ col
  · exact (baseField M).zero_mem

/-- **Every committed word of a circuit is base-valued**: under the base-field rows of any
commitment, the word of every coordinate (fixed, main, stage-2 and quotient) of every active
circuit takes values in the base field, at every point. -/
theorem circWord_baseRows_mem [Inhabited D] (sys : System F D) (com : Compiled.Committed K D)
    (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D) (p : ℕ × ℕ) (i : ℕ)
    (x : K) :
    circWord M sys (M.baseRows com) active logDegrees stage1 stage2 quot p i x ∈ baseField M := by
  unfold circWord
  split_ifs
  · cases sys.preprocessedCommit with
    | none => exact (baseField M).zero_mem
    | some root => exact colWord_baseRows_mem M com _ _ _ _ _ x
  · exact colWord_baseRows_mem M com _ _ _ _ _ x
  · exact colWord_baseRows_mem M com _ _ _ _ _ x
  · exact colWord_baseRows_mem M com _ _ _ _ _ x

end Words

/-! ## The Johnson ball around a base-valued word -/

section Ball

variable {M : StarkModel F EF K}

/-- **A polynomial close to a base-valued word has base-field coefficients.** Let `u` take base
values on the coset of `2 ^ (k + lb)` points, a height that exists in the field, and let `v`
have degree at most `2 ^ k` and agree with `u` on a set `B` of the coset holding a fraction `θ`
of it, with `1 < θ * 2 ^ lb`. Then every coefficient of `v` is in the base field.

`B` has more than `2 ^ k` points, all in the base field, at which `v` takes base values; `v` is
the Lagrange interpolant of those values. -/
theorem coeff_mem_base_of_agree {k lb : ℕ} {θ : ℝ} (hθ : 1 < θ * 2 ^ lb)
    (hh : k + lb ≤ TwoAdicOps.twoAdicity (F := F)) {u : K → K}
    (hu : ∀ x ∈ M.coset (k + lb), u x ∈ baseField M) {v : K[X]}
    (hdeg : v.degree < (2 ^ k + 1 : ℕ)) {B : Finset K} (hB : B ⊆ M.coset (k + lb))
    (hcard : θ * (M.coset (k + lb)).card ≤ B.card) (hagree : ∀ x ∈ B, u x = v.eval x) (n : ℕ) :
    v.coeff n ∈ Set.range M.base.toModel := by
  rw [M.card_coset hh] at hcard
  have hBcard : 2 ^ k + 1 ≤ B.card := by
    have h1 : ((2 ^ k : ℕ) : ℝ) < B.card := by
      have h2 : ((2 ^ (k + lb) : ℕ) : ℝ) = (2 : ℝ) ^ k * 2 ^ lb := by
        push_cast; rw [pow_add]
      rw [h2] at hcard
      have h3 : (2 : ℝ) ^ k < θ * ((2 : ℝ) ^ k * 2 ^ lb) := by
        have hpos : (0 : ℝ) < 2 ^ k := by positivity
        nlinarith
      push_cast
      linarith
    exact_mod_cast h1
  refine mem_baseField.mp (coeff_mem_subfield_of_eval_mem (baseField M) (s := B)
    (hdeg.trans_le (by exact_mod_cast hBcard)) (fun x hx => mem_baseField_of_mem_coset M (hB hx))
    (fun x hx => ?_) n)
  rw [← hagree x hx]
  exact hu x (hB hx)

/-- **Every tuple of the Johnson ball of an active circuit has base-field coefficients**, on
every coordinate, for the base-field rows of any commitment: the fixed, main, stage-2 and
quotient coordinates are all committed as base-field columns. The hypotheses are `1 < θ * 2 ^ lb`
for the blowup `2 ^ lb` of the system and a trace height `2 ^ k` with `k + lb` within the
two-adic subgroup; nothing depends on the folding arity. -/
theorem inBall_coeff_mem_base [Inhabited D] {sys : System F D} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ} {p : ℕ × ℕ}
    {m : ℕ} {v : Fin m → K[X]}
    (hv : InBall M sys (M.baseRows com) active logDegrees stage1 stage2 quot θ p v)
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup)
    (hh : logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (i : Fin m) (n : ℕ) : (v i).coeff n ∈ Set.range M.base.toModel := by
  obtain ⟨hdeg, B, hB, hcard, hagree⟩ := hv
  exact coeff_mem_base_of_agree hθ hh
    (fun x _ => circWord_baseRows_mem M sys com active logDegrees stage1 stage2 quot p i x)
    (hdeg i) hB hcard (fun x hx => hagree x hx i) n

omit [DecidableEq K] in
/-- A polynomial with base-field coefficients takes base values at base points. -/
theorem eval_mem_base_of_coeff_mem {P : K[X]} (hP : ∀ n, P.coeff n ∈ Set.range M.base.toModel)
    {x : K} (hx : x ∈ Set.range M.base.toModel) : P.eval x ∈ Set.range M.base.toModel :=
  mem_baseField.mp (eval_mem_subfield_of_coeff_mem (baseField M) (fun n => mem_baseField.mpr (hP n))
    (mem_baseField.mpr hx))

end Ball

/-! ## Trace heights of an accepted batch -/

section Heights

omit [DecidableEq K] [Field K] [FieldOps EF] [ExtensionOps F EF] in
/-- The shape check of the opening protocol bounds its first domain by the two-adicity. -/
theorem logMaxHeight_le_of_shapeOk' {InputProof CommitProof : Type} {params : FriParams}
    {shape : ClaimShape} {commitments : Array D} {points values : Array EF}
    {proof : FriProof F EF D InputProof CommitProof}
    (h : Fri.shapeOk (F := F) params shape commitments points values proof = true) :
    logMaxHeight params.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F) := by
  simp only [Fri.shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.2

omit [DecidableEq K] [Field K] [FieldOps EF] [ExtensionOps F EF] in
/-- The shape check of the opening protocol with variable arity bounds its first domain by the
two-adicity. -/
theorem logMaxHeight_le_of_shapeOkMultiArity' {InputProof CommitProof : Type} {arities : List ℕ}
    {params : FriParams} {shape : ClaimShape} {commitments : Array D} {points values : Array EF}
    {proof : FriProof F EF D InputProof CommitProof}
    (h : shapeOkMultiArity (F := F) arities params shape commitments points values proof =
      true) :
    logMaxHeight params.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F) := by
  simp only [shapeOkMultiArity, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.2

omit [DecidableEq K] [Field K] in
/-- `twoAdic_of_verifyBatchPinned`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem twoAdic_of_verifyBatchPinnedWith {qlog : Circuit F → ℕ}
    {σ : Type} [BEq D] [Inhabited D] {multiArity : Bool}
    {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ}
    {sys : System F D} (hfixed : sys.FixedOk)
    {pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (hacc : verifyBatchPinnedWith qlog multiArity inputMmcs friMmcs chal init sys pb = true) :
    ∀ q ∈ shardPairs pb.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) := by
  intro q hq
  obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
  obtain ⟨i, hh⟩ := Array.mem_iff_getElem?.mp hhdr
  simp only [verifyBatchPinnedWith, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc
  obtain ⟨⟨⟨-, hszb⟩, hpinsAll⟩, ⟨-, hall⟩, -⟩ := hacc
  have hsz : pb.batch.preamble.headers.size = pb.batch.proofs.size := beq_iff_eq.mp hszb
  have hi : i < pb.batch.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
  have hpins : shardPinsOk sys q.2.1.active (pb.pinned.getD i #[]) = true := by
    have hp' := hpinsAll
    simp only [pinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp'
    obtain ⟨hpsz, hpall⟩ := hp'
    have hpi : pb.pinned[i]? = some (pb.pinned.getD i #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
        (by have := (Array.getElem?_eq_some_iff.mp hh).1; omega), Option.getD_some]
    refine hpall (q.2.1, pb.pinned.getD i #[]) (List.mem_iff_getElem?.mpr ⟨i, ?_⟩)
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
    exact ⟨hh, hpi⟩
  have h := hall ((q.2.1, pb.batch.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, Array.getElem?_eq_getElem hi⟩)
  simp only [shardOkPinnedWith, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hshape, hactive⟩, -⟩, hlogs⟩, -, hcheck⟩ := h
  rw [hactive] at hp hpins
  rw [hlogs]
  have hshape' : ∀ ζ z0 : EF, logMaxHeight sys.fri.logBlowup (claimShape (openingClaimsPinned sys
      pb.batch.proofs[i] ζ z0 (pb.pinned.getD i #[]))) =
      logMaxHeight sys.fri.logBlowup (starkShape sys (ExtensionOps.degree (F := F) (EF := EF))
        pb.batch.proofs[i].active pb.batch.proofs[i].logDegrees) := fun ζ z0 => by
    rw [(claimShape_openingClaimsPinnedWith (qlog := qlog)) sys _ hshape hfixed _ _ _ hpins,
      logMaxHeight_starkShapePinned]
  refine (height_le_logMaxHeight_of_mem (d := ExtensionOps.degree (F := F) (EF := EF)) hp).trans ?_
  simp only [checkAfterChallengesPinned, Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨-, -⟩, -⟩, hver⟩ := hcheck.1
  cases multiArity
  · simp only [Bool.false_eq_true, ↓reduceIte, verifyClaimsFromTensor, verifyFromTensor,
      Bool.and_eq_true] at hver
    rw [← hshape']
    exact logMaxHeight_le_of_shapeOk' hver.2.1
  · simp only [↓reduceIte, verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
      verifyFromTensorWithSchedule, Bool.and_eq_true] at hver
    rw [← hshape']
    exact logMaxHeight_le_of_shapeOkMultiArity' hver.2.1

omit [DecidableEq K] [Field K] in
/-- **Every trace of an accepted pinned batch lies, with its blowup, within the two-adic
subgroup of the base field**, whatever the commitment schemes, the challenger and the arity:
the opening proof of every shard passes the shape check of the opening protocol, which bounds the
height of its first domain by the two-adicity, and the trace of every active circuit is a matrix
of that domain. -/
theorem twoAdic_of_verifyBatchPinned {σ : Type} [BEq D] [Inhabited D] {multiArity : Bool}
    {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ}
    {sys : System F D} (hfixed : sys.FixedOk)
    {pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (hacc : verifyBatchPinned multiArity inputMmcs friMmcs chal init sys pb = true) :
    ∀ q ∈ shardPairs pb.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
  twoAdic_of_verifyBatchPinnedWith (qlog := Stark.quotientLog) (hfixed := hfixed) (hacc := hacc)

end Heights

end Cryptix.CertiFRI.Exec.Stark
