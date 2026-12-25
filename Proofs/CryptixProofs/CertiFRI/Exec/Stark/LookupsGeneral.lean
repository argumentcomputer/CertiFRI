import CryptixProofs.CertiFRI.Exec.Stark.Meaning
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonBall

/-!
# The lookup sum of a circuit, for any columns satisfying its constraints

`lookupSum_of_not_constraintFail` (`Exec/Stark/Meaning.lean`) reads the lookup
messages of a proof off the polynomials its committed columns decode to
(`shardCols`), which exist only inside the unique-decoding radius. Beyond it a
committed column is explained by any member of a Johnson ball
(`Exec/Stark/JohnsonBall.lean`), and the lookup argument has to be read off the
member that satisfies the constraints. This file states the identity for an
arbitrary column assignment.

## Contents

* `colsPlainRow`, `colsItems`: the row of a circuit and the messages it sends,
  read off the fixed and the main columns of a column assignment `cols` alone.
* `colsItems_congr`: the messages only depend on the fixed and main columns.
* `lookupSum_of_not_circCFail`: if no constraint of the circuit at position
  `p` fails for `cols` (`CircCFail`), its lookups are plain and no message has
  a zero denominator, then the lookup sum leaving the circuit minus the one
  entering it is the lookup sum of `colsItems cols`.
* `lookupSum_of_forall_not_circCFail`: the same, telescoped over all active
  circuits, one column assignment per circuit.
* `lookupSum_of_not_constraintFail_shardCols`: the instance at `shardCols`,
  which is the statement of `lookupSum_of_not_constraintFail`.
* `lookupSum_colsOfTuple_of_not_circCFail`: the instance at the columns of a
  tuple of polynomials (`colsOfTuple`), as read off a Johnson ball.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

section General

variable (M : StarkModel F EF K) (sys : System F D)

/-- Row `r` of the circuit at position `p = (ci, pos)`, read off the column
assignment `cols`: the values of its fixed and main columns on rows `r` and
`r + 1` of the trace domain, the selectors, and neither lookup trace nor public
values. -/
noncomputable def colsPlainRow (logDegrees : Array ℕ) (p : ℕ × ℕ) (cols : Columns K) (r : ℕ) :
    RowValues K :=
  pointRow (sys.circuits.getD p.1 default) (2 ^ logDegrees.getD p.2 0)
    (M.gen (logDegrees.getD p.2 0))
    { pre := cols.pre, main := cols.main, stage2 := fun _ => 0, quotient := fun _ => 0 }
    #[] (M.gen (logDegrees.getD p.2 0) ^ r)

/-- The messages the circuit at position `p` sends on the rows of its trace
domain, with their multiplicities, read off the fixed and main columns of
`cols`. -/
noncomputable def colsItems (logDegrees : Array ℕ) (p : ℕ × ℕ) (cols : Columns K) :
    List (K × List K) :=
  circuitItems M.base.toModel (sys.circuits.getD p.1 default)
    (fun r => colsPlainRow M sys logDegrees p cols r) (2 ^ logDegrees.getD p.2 0)

variable {M sys}

omit [DecidableEq K] in
/-- The messages of a column assignment only depend on its fixed and main
columns. -/
theorem colsItems_congr {logDegrees : Array ℕ} {p : ℕ × ℕ} {cols cols' : Columns K}
    (hpre : cols.pre = cols'.pre) (hmain : cols.main = cols'.main) :
    colsItems M sys logDegrees p cols = colsItems M sys logDegrees p cols' := by
  unfold colsItems colsPlainRow
  rw [hpre, hmain]

omit [DecidableEq K] in
/-- The row of a circuit at a point of its trace domain agrees with
`colsPlainRow` on the fixed trace, the main trace and the selectors, whatever
the lookup trace and the public values. -/
private theorem rowAgree_colsPlainRow (logDegrees : Array ℕ) (p : ℕ × ℕ) (cols : Columns K)
    (publics : Array K) (r : ℕ) :
    RowAgree
      (pointRow (sys.circuits.getD p.1 default) (2 ^ logDegrees.getD p.2 0)
        (M.gen (logDegrees.getD p.2 0)) cols publics (M.gen (logDegrees.getD p.2 0) ^ r))
      (colsPlainRow M sys logDegrees p cols r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
/-- The messages of a circuit with plain lookups are the same on rows that
agree on the fixed trace, the main trace and the selectors. -/
private theorem circuitItems_congr_of_lookupsPlain (ι : F → K) {c : Circuit F}
    (hplain : c.LookupsPlain) {rows rows' : ℕ → RowValues K}
    (h : ∀ r, RowAgree (rows r) (rows' r)) (n : ℕ) :
    circuitItems ι c rows n = circuitItems ι c rows' n := by
  obtain ⟨k, hnodes, hlookups⟩ := hplain
  rw [circuitItems, circuitItems]
  refine List.flatMap_congr fun r _ => List.map_congr_left fun l hl => ?_
  obtain ⟨hm, hargs⟩ := hlookups l (Array.mem_toList_iff.mp hl)
  rw [getD_sweep_congr_of_plain ι _ k hnodes (h r) hm]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  exact getD_sweep_congr_of_plain ι _ k hnodes (h r) (hargs a (Array.mem_toList_iff.mp ha))

/-- **The lookup sum of one circuit, for any columns.** If no constraint of the
circuit at position `p = (ci, pos)` fails for the column assignment `cols`, its
lookups are plain, its trace domain exists in the field and no message it sends
has a zero denominator at the lookup challenges, then the lookup sum leaving
the circuit minus the one entering it is the lookup sum of the messages read
off the fixed and main columns of `cols`. Nothing is asked of the zeros. -/
theorem lookupSum_of_not_circCFail (h2 : (2 : K) ≠ 0) {logDegrees : Array ℕ} {β γ acc0 : K}
    {accs : Array K} {p : ℕ × ℕ} {cols : Columns K}
    (hplain : (sys.circuits.getD p.1 default).LookupsPlain)
    (htwo : logDegrees.getD p.2 0 ≤ TwoAdicOps.twoAdicity (F := F))
    (h : ¬ CircCFail M sys logDegrees β γ acc0 accs p cols)
    (hne : ∀ it ∈ colsItems M sys logDegrees p cols, β + (fpPoly it.2).eval γ ≠ 0) :
    accOut accs p.2 - accIn acc0 accs p.2 = lookupSum β γ (colsItems M sys logDegrees p cols) := by
  have hg : IsPrimitiveRoot (M.gen (logDegrees.getD p.2 0)) (2 ^ logDegrees.getD p.2 0) :=
    M.generator _ htwo
  have hn : ((2 ^ logDegrees.getD p.2 0 : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ h2
  have hcirc := logup_circuit_eq M.extData.isTable M.extData.basis_zero M.extData.d_pos
    M.base.toModel (sys.circuits.getD p.1 default) hg hn cols (shardPublics M β γ acc0 accs p.2)
  have hitems : circuitItems M.base.toModel (sys.circuits.getD p.1 default)
      (fun r => pointRow (sys.circuits.getD p.1 default) (2 ^ logDegrees.getD p.2 0)
        (M.gen (logDegrees.getD p.2 0)) cols (shardPublics M β γ acc0 accs p.2)
        (M.gen (logDegrees.getD p.2 0) ^ r)) (2 ^ logDegrees.getD p.2 0) =
      colsItems M sys logDegrees p cols :=
    circuitItems_congr_of_lookupsPlain M.base.toModel hplain
      (fun r => rowAgree_colsPlainRow (M := M) (sys := sys) logDegrees p cols
        (shardPublics M β γ acc0 accs p.2) r) _
  rw [show asm M.extData.basis M.extData.d
        ((shardPublics M β γ acc0 accs p.2).extract 0 M.extData.d) = β from
      M.extData.asm_publics_beta _ _ _ _,
    show asm M.extData.basis M.extData.d
        ((shardPublics M β γ acc0 accs p.2).extract M.extData.d (2 * M.extData.d)) = γ from
      M.extData.asm_publics_gamma _ _ _ _,
    show asm M.extData.basis M.extData.d
        ((shardPublics M β γ acc0 accs p.2).extract (2 * M.extData.d) (3 * M.extData.d)) =
        accIn acc0 accs p.2 from M.extData.asm_publics_acc _ _ _ _,
    show asm M.extData.basis M.extData.d
        ((shardPublics M β γ acc0 accs p.2).extract (3 * M.extData.d) (4 * M.extData.d)) =
        accOut accs p.2 from M.extData.asm_publics_next _ _ _ _, hitems] at hcirc
  refine hcirc (fun r hr i => ?_) hne
  -- The lookup constraints are the constraint values after the zeros.
  by_contra hval
  refine h ⟨r, hr, (sys.circuits.getD p.1 default).graph.zeros.size + i, ?_⟩
  rw [circRowVals, getD_constraintVals_logup]
  exact hval

/-- The instance of `lookupSum_of_not_circCFail` at the columns of a tuple of
polynomials, in the layout `pre ++ main ++ stage2 ++ quotient` of a Johnson
ball (`colsOfTuple`). -/
theorem lookupSum_colsOfTuple_of_not_circCFail (h2 : (2 : K) ≠ 0) {logDegrees : Array ℕ}
    {β γ acc0 : K} {accs : Array K} {p : ℕ × ℕ} {qw m : ℕ} {v : Fin m → K[X]}
    (hplain : (sys.circuits.getD p.1 default).LookupsPlain)
    (htwo : logDegrees.getD p.2 0 ≤ TwoAdicOps.twoAdicity (F := F))
    (h : ¬ CircCFail M sys logDegrees β γ acc0 accs p
      (colsOfTuple (sys.circuits.getD p.1 default) qw v))
    (hne : ∀ it ∈ colsItems M sys logDegrees p (colsOfTuple (sys.circuits.getD p.1 default) qw v),
      β + (fpPoly it.2).eval γ ≠ 0) :
    accOut accs p.2 - accIn acc0 accs p.2 =
      lookupSum β γ
        (colsItems M sys logDegrees p (colsOfTuple (sys.circuits.getD p.1 default) qw v)) :=
  lookupSum_of_not_circCFail h2 hplain htwo h hne

omit [DecidableEq K] in
/-- Lookup sums telescope over positions. If the difference of `a` between the
positions `pos + 1` and `pos` is the lookup sum of the messages of the element
at position `pos`, for the elements of a list at the positions from `n`, then
the difference of `a` between the end of the list and `n` is the lookup sum of
all these messages. -/
private theorem lookupSum_flatMap_zipIdx_gen {α : Type} (β γ : K) (a : ℕ → K)
    (f : α × ℕ → List (K × List K)) (l : List α) (n : ℕ)
    (h : ∀ p ∈ l.zipIdx n, a (p.2 + 1) - a p.2 = lookupSum β γ (f p)) :
    a (n + l.length) - a n = lookupSum β γ ((l.zipIdx n).flatMap f) := by
  induction l generalizing n with
  | nil =>
    rw [List.length_nil, Nat.add_zero, sub_self]
    rfl
  | cons x l ih =>
    have hx := h (x, n) (by rw [List.zipIdx_cons]; exact List.mem_cons_self)
    have hl := ih (n + 1) fun p hp =>
      h p (by rw [List.zipIdx_cons]; exact List.mem_cons_of_mem _ hp)
    rw [List.zipIdx_cons, List.flatMap_cons, lookupSum_append, ← hx, ← hl, List.length_cons,
      show n + (l.length + 1) = n + 1 + l.length by omega]
    ring

omit [DecidableEq K] in
/-- The lookup sum entering the circuit after position `pos` is the one leaving
the circuit at position `pos`. -/
private theorem accIn_succ_gen (acc0 : K) (accs : Array K) (pos : ℕ) :
    accIn acc0 accs (pos + 1) = accOut accs pos := by
  rw [accIn, ite_eq_right (Nat.succ_ne_zero pos), Nat.add_sub_cancel, accOut]

omit [DecidableEq K] in
/-- The lookup sum entering the position after the last lookup sum is the last
one, and the sum entering the first circuit if there is none. -/
private theorem accIn_size_gen (acc0 : K) (accs : Array K) :
    accIn acc0 accs accs.size = accs.back?.getD acc0 := by
  rw [accIn, Array.back?_eq_getElem?]
  split
  · next h0 =>
    rw [Array.getElem?_eq_none (by omega)]
    rfl
  · next h0 =>
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
    rfl

/-- **The lookup sums of a shard, for any columns.** Take one column assignment
`cols p` per active circuit `p`. If no constraint of any active circuit fails
for its columns, the lookups of the active circuits are plain, their trace
domains exist in the field, no message has a zero denominator at the lookup
challenges, and there is one lookup sum per active circuit, then the lookup sum
leaving the last active circuit is the sum entering the first plus the lookup
sum of the messages read off the fixed and main columns of the assignments. -/
theorem lookupSum_of_forall_not_circCFail (h2 : (2 : K) ≠ 0) {active : Array Bool}
    {logDegrees : Array ℕ} {β γ acc0 : K} {accs : Array K} (cols : ℕ × ℕ → Columns K)
    (h : ∀ p ∈ (activeIndices active).zipIdx,
      ¬ CircCFail M sys logDegrees β γ acc0 accs p (cols p))
    (hplain : ∀ p ∈ (activeIndices active).zipIdx,
      (sys.circuits.getD p.1 default).LookupsPlain)
    (htwo : ∀ p ∈ (activeIndices active).zipIdx,
      logDegrees.getD p.2 0 ≤ TwoAdicOps.twoAdicity (F := F))
    (hsize : accs.size = (activeIndices active).length)
    (hne : ∀ it ∈ (activeIndices active).zipIdx.flatMap
        (fun p => colsItems M sys logDegrees p (cols p)),
      β + (fpPoly it.2).eval γ ≠ 0) :
    accs.back?.getD acc0 =
      acc0 + lookupSum β γ ((activeIndices active).zipIdx.flatMap
        fun p => colsItems M sys logDegrees p (cols p)) := by
  have hstep : ∀ p ∈ (activeIndices active).zipIdx,
      accIn acc0 accs (p.2 + 1) - accIn acc0 accs p.2 =
        lookupSum β γ (colsItems M sys logDegrees p (cols p)) := by
    intro p hp
    rw [accIn_succ_gen]
    exact lookupSum_of_not_circCFail h2 (hplain p hp) (htwo p hp) (h p hp)
      fun it hit => hne it (List.mem_flatMap.mpr ⟨p, hp, hit⟩)
  have htel := lookupSum_flatMap_zipIdx_gen β γ (accIn acc0 accs)
    (fun p => colsItems M sys logDegrees p (cols p)) (activeIndices active) 0 hstep
  rw [Nat.zero_add, ← hsize, accIn_size_gen,
    show accIn acc0 accs 0 = acc0 from ite_eq_left rfl] at htel
  exact eq_add_of_sub_eq' htel

/-- The messages of `shardLookupItems` are those of `colsItems` at the
columns the committed columns decode to. -/
theorem shardLookupItems_eq_colsItems {θ : ℝ} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} (stage1 stage2 quot : D) :
    shardLookupItems M sys θ com active logDegrees stage1 =
      (activeIndices active).zipIdx.flatMap fun p =>
        colsItems M sys logDegrees p
          (shardCols M sys θ com active logDegrees stage1 stage2 quot p.2 p.1) :=
  rfl

/-- **`lookupSum_of_not_constraintFail` as an instance of the general
identity**, at the columns the committed columns decode to (`shardCols`). -/
theorem lookupSum_of_not_constraintFail_shardCols (h2 : (2 : K) ≠ 0) {θ : ℝ}
    {com : Compiled.Committed K D} {active : Array Bool} {logDegrees : Array ℕ}
    {stage1 stage2 quot : D} {β γ acc0 : K} {accs : Array K}
    (h : ¬ ConstraintFail M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs)
    (hplain : ∀ p ∈ (activeIndices active).zipIdx,
      (sys.circuits.getD p.1 default).LookupsPlain)
    (htwo : ∀ p ∈ (activeIndices active).zipIdx,
      logDegrees.getD p.2 0 ≤ TwoAdicOps.twoAdicity (F := F))
    (hsize : accs.size = (activeIndices active).length)
    (hne : ∀ it ∈ shardLookupItems M sys θ com active logDegrees stage1,
      β + (fpPoly it.2).eval γ ≠ 0) :
    (accs.back?.getD acc0) =
      acc0 + lookupSum β γ (shardLookupItems M sys θ com active logDegrees stage1) := by
  rw [shardLookupItems_eq_colsItems stage1 stage2 quot] at hne ⊢
  refine lookupSum_of_forall_not_circCFail h2
    (fun p => shardCols M sys θ com active logDegrees stage1 stage2 quot p.2 p.1)
    (fun p hp hfail => ?_) hplain htwo hsize hne
  obtain ⟨r, hr, idx, hval⟩ := hfail
  exact h ⟨p, hp, r, hr, idx, hval⟩

end General

end Cryptix.CertiFRI.Exec.Stark
