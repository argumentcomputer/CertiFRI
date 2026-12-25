import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFaithful2
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfInputRows
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Nested

/-!
# The reduced openings of the shifted honest engine

At round `r` the verifier reads, for each opening group `o` of the level `cum_r` (the `oIdx`-th
of the level), each column `col` of `o`, the claimed value `y` at the opening point `z` and the
opened value `v` at the query point `x`, and adds `decWeight oIdx col · (y - v) / (z - x)`
(`DecodeZk.toModel_reducedOpeningsTensor`). If `y = P(z)` and `v = P(x)` for a column polynomial
`P` and `x ≠ z`, the term is `decWeight oIdx col · deepQuot P z` at `x`. So the reduced opening is
the value at `x` of the level polynomial `lvlPoly`: the batched DEEP polynomial of the columns of
the level, with the verifier's weights.

For the shifted honest engine `algHonest2` the opened rows are the values of the honest column
polynomials (`colPolys`) at the query point, and the claimed values are their values at `ζ` and
at `g ζ`, `g` the generator of the trace domain of the circuit (`honestOpened`). Then
`RollInsAgree` is the statement that the level polynomial of round `r` is the reduced opening
`rollAt r` of the model (`LevelMatch`): the layout's weights and columns are those of the
verifier's level.

The key-level facts (`KeyOkR`): the key has no fixed traces (the model has no fixed columns),
its `n` active circuits are those of the model, the generator of the trace domain of each
circuit is the generator `C₀.g` of its layer, and no layer generator vanishes. The run-level fact:
`ζ` is not in the base field, so no opening point is a query point.

* `toModel_rosAt`: the verifier's reduced opening of round `r` as the sum over the level;
* `sum_eq_eval_lvlPoly`: that sum is the level polynomial at `x`, for honest claims and rows;
* `pointHonest_claims`, `widthsUniform_hcls`, `claim_hcls`, `shape_hcls`: the honest claims hold
  the values of the column polynomials at `ζ` and `g ζ`, with uniform widths, on the matrices of
  the layout;
* `openedRow_honest`: the opened rows of the honest content;
* `LevelMatch`: the layout's weights and columns are those of the verifier's levels;
* `rollInsAgree_honest2`: **`RollInsAgree`** for the shifted honest engine;
* `friFaithful_honest2_of`: `FriFaithful` for the shifted honest engine from these facts.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## The value of a DEEP quotient at a base point -/

section Deep

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- `deepQuot P z` at `x ≠ z` is `(P(z) - P(x)) / (z - x)`. -/
theorem eval_deepQuot {f : F[X]} {z : K} {x : F} (hx : algebraMap F K x ≠ z) :
    (deepQuot f z).eval (algebraMap F K x) =
      (aeval z f - algebraMap F K (f.eval x)) * (z - algebraMap F K x)⁻¹ := by
  have h1 := congrArg (eval (algebraMap F K x)) (X_sub_C_mul_deepQuot f z)
  rw [eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_C, eval_map_algebraMap,
    aeval_algebraMap_apply, coe_aeval_eq_eval] at h1
  have hne : z - algebraMap F K x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hne' : algebraMap F K x - z ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_mul_inv_iff_mul_eq₀ hne]
  have h2 : (deepQuot f z).eval (algebraMap F K x) =
      (algebraMap F K (f.eval x) - aeval z f) * (algebraMap F K x - z)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hne', mul_comm, h1]
  rw [h2]
  field_simp
  ring

end Deep

/-! ## The reduced opening of a round as a sum over its level -/

section Sum

/-- The tensor challenges with the schedule `sched`, as `DecodeZk.decWeight` reads them. -/
def tcOf (sched : TensorSchedule Ext) : TensorChallenges Ext :=
  ⟨sched, #[], true, #[]⟩

/-- The claims of `a` at the run challenges `c`. -/
def clsAt (pk : ProvingKey) (a : HidingAlg) (c : RunChal) : Array (CommitmentOpening Ext Digest) :=
  claimsOfRun pk.pub (srAt c) (a.opened c.stark)

/-- The opened input rows of query `t` of `a` at the run challenges `c`. -/
def rowsOf (pk : ProvingKey) (a : HidingAlg) (c : RunChal) (t : ℕ) :
    Array (Array (Array Goldilocks)) :=
  (algPartAt pk a c).inputRows.map fun o => o.getD t #[]

/-- The opening groups of round `r`. -/
def opsOf (pk : ProvingKey) (a : HidingAlg) (c : RunChal) (r : ℕ) : List OpeningRef :=
  levelOpenings pk.pub.sys.fri.logBlowup (claimShape (clsAt pk a c)) (pubLogMaxHeight pk.pub)
    (cumLogArity (pubSchedule pk.pub) r)

/-- **The reduced opening of round `r`**, read in the model: the sum over the opening groups of
the level and their columns of `decWeight · (claimed − opened) / (z − x)`. -/
theorem toModel_rosAt (pk : ProvingKey) (a : HidingAlg) (c : RunChal) (t : ℕ) {r : ℕ}
    (hr : r ≤ (pubSchedule pk.pub).length)
    (hcum : cumLogArity (pubSchedule pk.pub) r ≤ pubLogMaxHeight pk.pub)
    (hw : ∀ o ∈ opsOf pk a c r, (claimedRow (claimValues (clsAt pk a c)) o).size =
      (openedRow (rowsOf pk a c t) o.batch o.matrix).size) :
    GoldilocksExt3.toModel ((rosAt pk a c t).getD r 0) =
      ((opsOf pk a c r).zipIdx.map fun (o, oIdx) =>
        ∑ col : Fin (claimedRow (claimValues (clsAt pk a c)) o).size,
          DecodeZk.decWeight (tcOf c.sched) oIdx col *
            ((GoldilocksExt3.toModel ((claimedRow (claimValues (clsAt pk a c)) o).getD col 0) -
                algebraMap GoldilocksField Fp3Model (Goldilocks.toZMod
                  ((openedRow (rowsOf pk a c t) o.batch o.matrix).getD col 0))) *
              (GoldilocksExt3.toModel ((claimPoints (clsAt pk a c)).getD o.pointIdx 0) -
                algebraMap GoldilocksField Fp3Model (DecodeZk.ldePoint (pubLogMaxHeight pk.pub)
                  (cumLogArity (pubSchedule pk.pub) r) (c.indices.getD t 0)))⁻¹)).sum := by
  have hj : cumLogArity (pubSchedule pk.pub) r < pubLogMaxHeight pk.pub + 1 :=
    Nat.lt_succ_of_le hcum
  have key := DecodeZk.toModel_reducedOpeningsTensor (pubLogMaxHeight pk.pub)
    (pubLogMaxHeight pk.pub)
    (fun j => levelOpenings pk.pub.sys.fri.logBlowup (claimShape (clsAt pk a c))
      (pubLogMaxHeight pk.pub) j) (tcOf c.sched) (claimPoints (clsAt pk a c))
    (claimValues (clsAt pk a c)) (rowsOf pk a c t) (c.indices.getD t 0) ⟨_, hj⟩ hw
  refine Eq.trans ?_ key
  congr 1
  have hlt : r < (pubSchedule pk.pub).length + 1 := Nat.lt_succ_of_le hr
  unfold rosAt rowsOf clsAt tcOf
  simp only [reducedOpeningsTensorMulti, reducedOpeningsTensor, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, hlt, hj, ↓reduceDIte, Option.getD_some]

/-- **The level polynomial**: the batched DEEP polynomial of the columns `P b m col` of the
opening groups `ops`, opening group `oIdx` at its point with weight `decWeight oIdx col`. -/
noncomputable def lvlPoly (P : ℕ → ℕ → ℕ → GoldilocksField[X]) (sched : TensorSchedule Ext)
    (pts : Array Ext) (ops : List OpeningRef) : Fp3Model[X] :=
  (ops.zipIdx.map fun oo => ∑ col ∈ Finset.range oo.1.width,
    C (DecodeZk.decWeight (tcOf sched) oo.2 col) *
      deepQuot (P oo.1.batch oo.1.matrix col)
        (GoldilocksExt3.toModel (pts.getD oo.1.pointIdx 0))).sum

/-- **Honest claims and rows reduce to the level polynomial**: if every claimed value is the
value of its column polynomial at the opening point, every opened value its value at `x`, and
`x` is no opening point, the verifier's sum is the level polynomial at `x`. -/
theorem sum_eq_eval_lvlPoly (P : ℕ → ℕ → ℕ → GoldilocksField[X]) (sched : TensorSchedule Ext)
    (pts vals : Array Ext) (rows : Array (Array (Array Goldilocks))) (ops : List OpeningRef)
    (x : GoldilocksField)
    (hcl : ∀ o ∈ ops, ∀ col < o.width, GoldilocksExt3.toModel ((claimedRow vals o).getD col 0) =
      aeval (GoldilocksExt3.toModel (pts.getD o.pointIdx 0)) (P o.batch o.matrix col))
    (hop : ∀ o ∈ ops, ∀ col < o.width,
      Goldilocks.toZMod ((openedRow rows o.batch o.matrix).getD col 0) =
        (P o.batch o.matrix col).eval x)
    (hoff : ∀ o ∈ ops, ∀ col < o.width,
      algebraMap GoldilocksField Fp3Model x ≠ GoldilocksExt3.toModel (pts.getD o.pointIdx 0)) :
    (ops.zipIdx.map fun (o, oIdx) =>
      ∑ col : Fin (claimedRow vals o).size,
        DecodeZk.decWeight (tcOf sched) oIdx col *
          ((GoldilocksExt3.toModel ((claimedRow vals o).getD col 0) -
              algebraMap GoldilocksField Fp3Model (Goldilocks.toZMod
                ((openedRow rows o.batch o.matrix).getD col 0))) *
            (GoldilocksExt3.toModel (pts.getD o.pointIdx 0) -
              algebraMap GoldilocksField Fp3Model x)⁻¹)).sum =
      (lvlPoly P sched pts ops).eval (algebraMap GoldilocksField Fp3Model x) := by
  unfold lvlPoly
  rw [eval_listSum, List.map_map]
  congr 1
  refine List.map_congr_left fun oo hoo => ?_
  obtain ⟨o, oIdx⟩ := oo
  have ho := List.fst_mem_of_mem_zipIdx hoo
  have hsz : (claimedRow vals o).size = o.width := Array.size_ofFn
  simp only [Function.comp_apply, eval_finsetSum, eval_mul, eval_C]
  rw [Fin.sum_univ_eq_sum_range (fun col => DecodeZk.decWeight (tcOf sched) oIdx col *
      ((GoldilocksExt3.toModel ((claimedRow vals o).getD col 0) -
          algebraMap GoldilocksField Fp3Model (Goldilocks.toZMod
            ((openedRow rows o.batch o.matrix).getD col 0))) *
        (GoldilocksExt3.toModel (pts.getD o.pointIdx 0) -
          algebraMap GoldilocksField Fp3Model x)⁻¹)) ((claimedRow vals o).size), hsz]
  refine Finset.sum_congr rfl fun col hcol => ?_
  have hc : col < o.width := Finset.mem_range.mp hcol
  rw [hcl o ho col hc, hop o ho col hc, eval_deepQuot (hoff o ho col hc)]
end Sum

/-! ## The honest claims and rows -/

theorem mem_points_matrixOpening {k : ℕ} {pts : List Ext} {rows : Array (Array Ext)}
    {po : PointOpening Ext} (h : po ∈ (matrixOpening k pts rows).points) :
    (po.point, po.values) ∈ pts.zip rows.toList := by
  simp only [matrixOpening, List.mem_toArray, List.mem_map] at h
  obtain ⟨pr, hpr, rfl⟩ := h
  exact hpr

theorem toModel_nextPoint (k : ℕ) (z : Ext) :
    GoldilocksExt3.toModel (nextPoint (F := Goldilocks) k z) =
      algebraMap GoldilocksField Fp3Model
        (Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)) *
        GoldilocksExt3.toModel z := by
  unfold nextPoint
  rw [GoldilocksExt3.toModel_mul, mul_comm]
  congr 1

/-- What an opening point of an honest matrix holds: the values of the column polynomials `fs`
at the point, which is `ζ` or `g · ζ` for a nonzero base element `g`. -/
def PointHonest (ζ : Ext) (fs : List GoldilocksField[X]) (po : PointOpening Ext) : Prop :=
  po.values = evalsAt (GoldilocksExt3.toModel po.point) fs ∧
    (GoldilocksExt3.toModel po.point = GoldilocksExt3.toModel ζ ∨
      ∃ g : GoldilocksField, g ≠ 0 ∧
        GoldilocksExt3.toModel po.point = algebraMap GoldilocksField Fp3Model g *
          GoldilocksExt3.toModel ζ)

theorem pointHonest_one {ζ : Ext} {fs : List GoldilocksField[X]} {po : PointOpening Ext}
    (h : (po.point, po.values) ∈ [ζ].zip [evalsAt (GoldilocksExt3.toModel ζ) fs]) :
    PointHonest ζ fs po := by
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨by rw [h2, h1], Or.inl (by rw [h1])⟩

theorem pointHonest_two {ζ nx : Ext} {fs : List GoldilocksField[X]} {po : PointOpening Ext}
    {g : GoldilocksField} (hg : g ≠ 0)
    (hnx : GoldilocksExt3.toModel nx =
      algebraMap GoldilocksField Fp3Model g * GoldilocksExt3.toModel ζ)
    (h : (po.point, po.values) ∈ [ζ, nx].zip [evalsAt (GoldilocksExt3.toModel ζ) fs,
      evalsAt (algebraMap GoldilocksField Fp3Model g * GoldilocksExt3.toModel ζ) fs]) :
    PointHonest ζ fs po := by
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by rw [h2, h1], Or.inl (by rw [h1])⟩
  · exact ⟨by rw [h2, h1, hnx], Or.inr ⟨g, hg, by rw [h1, hnx]⟩⟩

variable {n w S P R WR : ℕ}

section Honest

variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (cls : ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR)

/-- **The honest column polynomials** of matrix `j` of input batch `b`, at the challenges `ch`:
the main columns, the lookup columns and the mask, the quotient slices and the randomizer. -/
noncomputable def colPolys (ch : StarkChal) : ℕ → ℕ → List GoldilocksField[X]
  | 0, j => if h : j < n then mainPolys C₀ cl (wt 0 0).1 r.1 ⟨j, h⟩ else []
  | 1, j => if h : j < n then lookPolys C₀ cl (witAtE wt ch.beta ch.gamma).1 r.1 ⟨j, h⟩
      else if j = n then maskPolys C₀ r.1 else []
  | 2, j => if h : j < n then
        slicePolys (circCh C₀ numAt cls ⟨ch.beta, ch.gamma, ch.alpha, 0⟩)
          (witAtE wt ch.beta ch.gamma).1 (witAtE wt ch.beta ch.gamma).2 r.1 ⟨j, h⟩
      else if j = n then randPolys C₀ r.2 else []
  | _, _ => []

/-- Column `col` of matrix `j` of input batch `b`. -/
noncomputable def colPoly (ch : StarkChal) (b j col : ℕ) : GoldilocksField[X] :=
  (colPolys C₀ numAt cl cls wt r ch b j).getD col 0

/-- **Every opening point of the honest claims is honest**: matrix `j` of batch `b` holds the
values of the honest column polynomials at `ζ` or at `g ζ`. -/
theorem pointHonest_claims (pk : ProvingKey) (pre : StarkChal → Array (Array (Array Ext)))
    (c : RunChal) (hpre : pk.pub.sys.preprocessedCommit = none)
    (hact : (activeIndices pk.pub.active).length = n)
    (hgen : ∀ cc : Fin n, Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks)
      (pk.pub.logDegrees.getD cc.val 0)) = C₀.g (C₀.lay cc))
    (hgne : ∀ h, C₀.g h ≠ 0) {b j : ℕ}
    {cb : CommitmentOpening Ext Digest} {M : MatrixOpening Ext} {po : PointOpening Ext}
    (hcb : (claimsOfRun pk.pub (srAt c)
      (honestOpened C₀ numAt cl pre cls wt r c.stark))[b]? = some cb)
    (hM : cb.matrices[j]? = some M) (hpo : po ∈ M.points) :
    PointHonest c.stark.zeta (colPolys C₀ numAt cl cls wt r c.stark b j) po := by
  simp only [claimsOfRun, openingClaimsZk, shardWith, hpre] at hcb
  have hnx : ∀ (hj : j < n), GoldilocksExt3.toModel
      (nextPoint (F := Goldilocks) (pk.pub.logDegrees.getD (0 + j) 0) (srAt c).ch.zeta) =
      algebraMap GoldilocksField Fp3Model (C₀.g (C₀.lay ⟨j, hj⟩)) *
        GoldilocksExt3.toModel c.stark.zeta := by
    intro hj
    rw [toModel_nextPoint, Nat.zero_add, hgen ⟨j, hj⟩]
    rfl
  rcases b with _ | _ | _ | b
  · simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq,
      Array.append_empty] at hcb
    subst hcb
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
      Option.map_map, Option.map_eq_some_iff] at hM
    obtain ⟨a, ha, rfl⟩ := hM
    have hj : j < n := hact ▸ (List.getElem?_eq_some_iff.mp ha).1
    have hpo' := mem_points_matrixOpening hpo
    dsimp only at hpo'
    rw [Nat.zero_add] at hpo'
    rw [Nat.zero_add] at hnx
    have hget : (honestOpened C₀ numAt cl pre cls wt r c.stark).stage1.getD j #[] =
        #[evalsAt (GoldilocksExt3.toModel c.stark.zeta) (colPolys C₀ numAt cl cls wt r c.stark 0 j),
          evalsAt (algebraMap GoldilocksField Fp3Model (C₀.g (C₀.lay ⟨j, hj⟩)) *
            GoldilocksExt3.toModel c.stark.zeta) (colPolys C₀ numAt cl cls wt r c.stark 0 j)] := by
      simp [honestOpened, colPolys, hj, Array.getD_eq_getD_getElem?]
    rw [hget] at hpo'
    exact pointHonest_two (hgne _) (hnx hj) hpo'
  · simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Array.append_empty] at hcb
    subst hcb
    by_cases hj : j < n
    · rw [Array.getElem?_append_left (by simpa [hact] using hj)] at hM
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
        Option.map_map, Option.map_eq_some_iff] at hM
      obtain ⟨a, ha, rfl⟩ := hM
      have hpo' := mem_points_matrixOpening hpo
      dsimp only at hpo'
      rw [Nat.zero_add] at hpo'
      rw [Nat.zero_add] at hnx
      have hget : (honestOpened C₀ numAt cl pre cls wt r c.stark).stage2.getD j #[] =
          #[evalsAt (GoldilocksExt3.toModel c.stark.zeta)
              (colPolys C₀ numAt cl cls wt r c.stark 1 j),
            evalsAt (algebraMap GoldilocksField Fp3Model (C₀.g (C₀.lay ⟨j, hj⟩)) *
              GoldilocksExt3.toModel c.stark.zeta)
              (colPolys C₀ numAt cl cls wt r c.stark 1 j)] := by
        simp [honestOpened, colPolys, hj, Array.getD_eq_getD_getElem?,
          Array.getElem?_append_left]
      rw [hget] at hpo'
      exact pointHonest_two (hgne _) (hnx hj) hpo'
    · rw [Array.getElem?_append_right (by simpa [hact] using hj)] at hM
      simp only [List.length_map, List.length_zipIdx, List.size_toArray, hact] at hM
      by_cases hu : usesAccMask n = true
      · rw [ite_eq_left hu] at hM
        have hn1 : 1 < n := of_decide_eq_true hu
        have hjn : j = n := by
          rcases h : j - n with _ | k
          · omega
          · rw [h] at hM
            simp at hM
        subst hjn
        simp only [List.getElem?_toArray, Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hM
        subst hM
        have hpo' := mem_points_matrixOpening hpo
        have hget : (honestOpened C₀ numAt cl pre cls wt r c.stark).stage2.getD j #[] =
            #[evalsAt (GoldilocksExt3.toModel c.stark.zeta)
              (colPolys C₀ numAt cl cls wt r c.stark 1 j)] := by
          simp [honestOpened, colPolys, hn1, Array.getD_eq_getD_getElem?, Array.getElem_push]
        rw [hget] at hpo'
        exact pointHonest_one hpo'
      · rw [ite_eq_right hu] at hM
        simp at hM
  · simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Array.append_empty] at hcb
    subst hcb
    by_cases hj : j < n
    · rw [Array.getElem?_append_left (by simpa [hact] using hj)] at hM
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
        Option.map_map, Option.map_eq_some_iff] at hM
      obtain ⟨a, ha, rfl⟩ := hM
      have hpo' := mem_points_matrixOpening hpo
      dsimp only at hpo'
      rw [Nat.zero_add] at hpo'
      have hget : (honestOpened C₀ numAt cl pre cls wt r c.stark).quotient.getD j #[] =
          #[evalsAt (GoldilocksExt3.toModel c.stark.zeta)
              (colPolys C₀ numAt cl cls wt r c.stark 2 j)] := by
        have hcol : colPolys C₀ numAt cl cls wt r c.stark 2 j =
            slicePolys (circCh C₀ numAt cls c.stark) (witAtE wt c.stark.beta c.stark.gamma).1
              (witAtE wt c.stark.beta c.stark.gamma).2 r.1 ⟨j, hj⟩ := by
          simp only [colPolys, dite_eq_left hj]
          rfl
        rw [hcol]
        simp [honestOpened, hj, Nat.ne_of_lt hj, Array.getD_eq_getD_getElem?, Array.getElem?_push]
      rw [hget] at hpo'
      exact pointHonest_one hpo'
    · rw [Array.getElem?_append_right (by simpa [hact] using hj)] at hM
      simp only [List.length_map, List.length_zipIdx, List.size_toArray, hact] at hM
      have hjn : j = n := by
        rcases h : j - n with _ | k
        · omega
        · rw [h] at hM
          simp at hM
      subst hjn
      simp only [List.getElem?_toArray, Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hM
      subst hM
      have hpo' := mem_points_matrixOpening hpo
      have hget : (honestOpened C₀ numAt cl pre cls wt r c.stark).quotient.getD j #[] =
          #[evalsAt (GoldilocksExt3.toModel c.stark.zeta)
            (colPolys C₀ numAt cl cls wt r c.stark 2 j)] := by
        simp [honestOpened, colPolys, Array.getD_eq_getD_getElem?, Array.getElem_push]
      rw [hget] at hpo'
      exact pointHonest_one hpo'
  · simp at hcb

/-- The key-level facts the honest claims need: no fixed traces, `n` active circuits, the
generator of the trace domain of each active circuit is that of its layer, and no layer
generator vanishes. -/
structure KeyOkR (pk : ProvingKey) : Prop where
  pre : pk.pub.sys.preprocessedCommit = none
  act : (activeIndices pk.pub.active).length = n
  gen : ∀ cc : Fin n, Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks)
    (pk.pub.logDegrees.getD cc.val 0)) = C₀.g (C₀.lay cc)
  gne : ∀ h, C₀.g h ≠ 0

/-- The honest claims at the run challenges `c`. -/
noncomputable abbrev hcls (pk : ProvingKey) (pre : StarkChal → Array (Array (Array Ext)))
    (c : RunChal) :
    Array (CommitmentOpening Ext Digest) :=
  claimsOfRun pk.pub (srAt c) (honestOpened C₀ numAt cl pre cls wt r c.stark)

theorem toModel_getD_evalsAt (z : Fp3Model) (fs : List GoldilocksField[X]) {col : ℕ}
    (h : col < fs.length) :
    GoldilocksExt3.toModel ((evalsAt z fs).getD col 0) = aeval z (fs.getD col 0) := by
  simp [evalsAt, Array.getD_eq_getD_getElem?, h, List.getD_eq_getElem?_getD, toModel_eOf]

variable {C₀}

/-- **The honest claims have uniform widths.** -/
theorem widthsUniform_hcls {pk : ProvingKey} (hk : KeyOkR C₀ pk)
    (pre : StarkChal → Array (Array (Array Ext))) (c : RunChal) :
    widthsUniform (hcls C₀ numAt cl cls wt r pk pre c) = true := by
  rw [widthsUniform, Array.all_eq_true_iff_forall_mem]
  intro cb hcb
  rw [Array.all_eq_true_iff_forall_mem]
  intro M hM
  rw [Array.all_eq_true_iff_forall_mem]
  intro po hpo
  obtain ⟨b, hb⟩ := Array.mem_iff_getElem?.mp hcb
  obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hM
  have hsz : ∀ q ∈ M.points, q.values.size = (colPolys C₀ numAt cl cls wt r c.stark b j).length :=
    fun q hq => by
      rw [(pointHonest_claims C₀ numAt cl cls wt r pk pre c hk.pre hk.act hk.gen hk.gne hb hj
        hq).1, size_evalsAt]
  unfold claimedWidth
  obtain ⟨q, hq⟩ : ∃ q, M.points[0]? = some q := by
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hpo
    have := (Array.getElem?_eq_some_iff.mp hi).1
    exact ⟨M.points[0], Array.getElem?_eq_getElem (by omega)⟩
  rw [hq, beq_iff_eq, hsz po hpo]
  exact (hsz q (Array.mem_of_getElem? hq)).symm

/-- **The claimed values of the honest claims** are the values of the column polynomials at
the opening points, which are `ζ` or `g ζ`. -/
theorem claim_hcls {pk : ProvingKey} (hk : KeyOkR C₀ pk)
    (pre : StarkChal → Array (Array (Array Ext))) (c : RunChal) {o : OpeningRef}
    (ho : o ∈ openingRefs pk.pub.sys.fri.logBlowup
      (claimShape (hcls C₀ numAt cl cls wt r pk pre c))) {col : ℕ} (hcol : col < o.width) :
    GoldilocksExt3.toModel
        ((claimedRow (claimValues (hcls C₀ numAt cl cls wt r pk pre c)) o).getD col 0) =
      aeval (GoldilocksExt3.toModel
          ((claimPoints (hcls C₀ numAt cl cls wt r pk pre c)).getD o.pointIdx 0))
        (colPoly C₀ numAt cl cls wt r c.stark o.batch o.matrix col) ∧
    (GoldilocksExt3.toModel
        ((claimPoints (hcls C₀ numAt cl cls wt r pk pre c)).getD o.pointIdx 0) =
      GoldilocksExt3.toModel c.stark.zeta ∨
      ∃ g : GoldilocksField, g ≠ 0 ∧
        GoldilocksExt3.toModel
            ((claimPoints (hcls C₀ numAt cl cls wt r pk pre c)).getD o.pointIdx 0) =
          algebraMap GoldilocksField Fp3Model g * GoldilocksExt3.toModel c.stark.zeta) := by
  have hr := Exec.HonestTensor.claimOf_mem ho hcol
  obtain ⟨cb, M, po, hcb, hM, hpo, -, hc, hpt, hval⟩ :=
    Exec.Stark.exists_opening_of_mem_claimRefs _ _ (widthsUniform_hcls numAt cl cls wt r hk pre c)
      hr 0
  obtain ⟨hv, hz⟩ :=
    pointHonest_claims C₀ numAt cl cls wt r pk pre c hk.pre hk.act hk.gen hk.gne hcb hM hpo
  simp only [Exec.HonestTensor.claimOf] at hpt hval hc
  have hcl : (claimedRow (claimValues (hcls C₀ numAt cl cls wt r pk pre c)) o).getD col 0 =
      (claimValues (hcls C₀ numAt cl cls wt r pk pre c)).getD (o.valueStart + col) 0 := by
    rw [claimedRow, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hcol,
      Option.getD_some]
  rw [hpt, hcl, hval]
  refine ⟨?_, hz⟩
  rw [hv] at hc ⊢
  rw [size_evalsAt] at hc
  exact toModel_getD_evalsAt _ _ hc

/-- An opening group of a shape is about a matrix of the shape opened at some point. -/
theorem exists_numPoints_of_mem_openingRefs {lb : ℕ} {shape : ClaimShape} {o : OpeningRef}
    (ho : o ∈ openingRefs lb shape) :
    ∃ mats ms, shape[o.batch]? = some mats ∧ mats[o.matrix]? = some ms ∧
      o.logHeight = ms.logDegree + lb ∧ o.width = ms.width ∧ ms.numPoints ≠ 0 := by
  have h := Exec.mem_pointRefs_of_mem_openingRefs ho
  simp only [pointRefs, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_replicate] at h
  obtain ⟨⟨mats, b⟩, hb, ⟨m, mi⟩, hm, hn, he⟩ := h
  simp only [PointRef.mk.injEq] at he
  obtain ⟨rfl, rfl, h1, h2⟩ := he
  exact ⟨mats, m, hb, hm, h1, h2, hn⟩

theorem size_hcls {pk : ProvingKey} (hk : KeyOkR C₀ pk)
    (pre : StarkChal → Array (Array (Array Ext))) (c : RunChal) :
    (hcls C₀ numAt cl cls wt r pk pre c).size = 3 := by
  simp [hcls, claimsOfRun, openingClaimsZk, hk.pre]

/-- **The opening groups of the honest claims**: an input batch `b < 3`, a matrix `j` of the
batch, at the log height of the layout, with as many columns as honest column polynomials. -/
theorem shape_hcls {pk : ProvingKey} (hk : KeyOkR C₀ pk)
    (pre : StarkChal → Array (Array (Array Ext))) (c : RunChal) {o : OpeningRef}
    (ho : o ∈ openingRefs pk.pub.sys.fri.logBlowup
      (claimShape (hcls C₀ numAt cl cls wt r pk pre c))) :
    o.batch < 3 ∧ o.matrix < ((pubLogDegrees pk.pub).getD o.batch []).length ∧
      o.logHeight = hgtOf pk.pub o.batch o.matrix ∧
      o.width = (colPolys C₀ numAt cl cls wt r c.stark o.batch o.matrix).length := by
  obtain ⟨mats, ms, hmats, hms, hh, hw, hn⟩ := exists_numPoints_of_mem_openingRefs ho
  simp only [claimShape, List.getElem?_map, Array.getElem?_toList, Option.map_eq_some_iff] at hmats
  obtain ⟨cb, hcb, rfl⟩ := hmats
  simp only [List.getElem?_map, Array.getElem?_toList, Option.map_eq_some_iff] at hms
  obtain ⟨M, hM, rfl⟩ := hms
  have hb : o.batch < 3 := by
    have := (Array.getElem?_eq_some_iff.mp hcb).1
    rwa [size_hcls numAt cl cls wt r hk pre c] at this
  have hlog : pubLogDegrees pk.pub = claimLogDegrees (hcls C₀ numAt cl cls wt r pk pre c) :=
    (claimLogDegrees_claimsOfRun _ _ _).symm
  have hj : o.matrix < cb.matrices.size := (Array.getElem?_eq_some_iff.mp hM).1
  refine ⟨hb, ?_, ?_, ?_⟩
  · simp [hlog, claimLogDegrees, List.getD_eq_getElem?_getD, hcb, hj]
  · rw [hh, hgtOf, hlog]
    simp [claimLogDegrees, List.getD_eq_getElem?_getD, hcb, hM]
  · rw [hw]
    dsimp only at hn ⊢
    obtain ⟨q, hq⟩ : ∃ q, M.points[0]? = some q :=
      ⟨M.points[0], Array.getElem?_eq_getElem (by omega)⟩
    unfold claimedWidth
    rw [hq]
    dsimp only
    rw [(pointHonest_claims C₀ numAt cl cls wt r pk pre c hk.pre hk.act hk.gen hk.gne hcb hM
      (Array.mem_of_getElem? hq)).1, size_evalsAt]

theorem getD_rowsAt_layBatch (pub : SinglePublic) (b : ℕ) (wd : ℕ → ℕ)
    (rows : ℕ → ℕ → Array Goldilocks) (params : FriParams) (shape : ClaimShape)
    (indices : Array ℕ) (hL : logMaxHeight params.logBlowup shape = pubLogMaxHeight pub) {t : ℕ}
    (ht : t < params.numQueries) {j : ℕ} (hj : j < ((pubLogDegrees pub).getD b []).length) :
    (((inputIdx params shape indices (layBatch pub b wd rows)).map
        (Merkle.rowsAt (layBatch pub b wd rows))).getD t #[]).getD j #[] =
      rows j (indices.getD t 0 >>> (pubLogMaxHeight pub - hgtOf pub b j)) := by
  rw [rowsAt_inputIdx_layBatch pub b wd rows params shape indices hL]
  rw [List.getD_eq_getElem?_getD] at hj
  simp [Array.getD_eq_getD_getElem?, ht, hj]

/-- **The opened rows of the honest content**: matrix `j` of input batch `b` at query `t` holds
the values of the honest column polynomials at the query point of its level. -/
theorem openedRow_honest {pk : ProvingKey} (hk : KeyOkR C₀ pk) (W : AlgWidths)
    (pre : StarkChal → Array (Array (Array Ext)))
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (c : RunChal) {t : ℕ}
    (ht : t < pk.pub.sys.fri.numQueries) {b j : ℕ} (hb : b < 3)
    (hj : j < ((pubLogDegrees pk.pub).getD b []).length) :
    openedRow (rowsOf pk (algOf pk.pub W (honestVals C₀ numAt cl (pubLogMaxHeight pk.pub)
        (hgtOf pk.pub) pre cls wt r fri fin)) c t) b j =
      ldeRow (pubLogMaxHeight pk.pub) (hgtOf pk.pub b j)
        (colPolys C₀ numAt cl cls wt r c.stark b j)
        (c.indices.getD t 0 >>> (pubLogMaxHeight pk.pub - hgtOf pk.pub b j)) := by
  have hL := logMaxHeight_claimsOfRun pk.pub (srAt c)
    ((honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre cls wt
      r fri fin).opened c.stark)
  rcases b with _ | _ | _ | b
  rotate_left 3
  · omega
  all_goals simp only [rowsOf, algPartAt, inputMats, hk.pre, openedRow, List.append_nil,
    List.map_cons, List.map_nil, algOf, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    List.getElem?_toArray, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some,
    Option.getD_some]
  · have h := getD_rowsAt_layBatch _ _ W.stage1
      (honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre cls wt r
        fri fin).stage1 _ _ c.indices hL ht hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
    rw [h]
    rfl
  · have h := getD_rowsAt_layBatch _ _ W.stage2
      ((honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre cls wt r
        fri fin).stage2 c.stark.beta c.stark.gamma) _ _ c.indices hL ht hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
    rw [h]
    rfl
  · have h := getD_rowsAt_layBatch _ _ W.quotient
      ((honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre cls wt r
        fri fin).quotient c.stark.beta c.stark.gamma c.stark.alpha) _ _ c.indices hL ht hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
    rw [h]
    rfl

end Honest

/-! ## `RollInsAgree` for the shifted honest engine -/

variable {kOpen mw mo nR : ℕ}

theorem getD_ldeRow (nLog hgt : ℕ) (fs : List GoldilocksField[X]) (rr : ℕ) {col : ℕ}
    (h : col < fs.length) :
    (ldeRow nLog hgt fs rr).getD col 0 =
      gOf ((fs.getD col 0).eval (rowPoint nLog (nLog - hgt) rr)) := by
  simp [ldeRow, Array.getD_eq_getD_getElem?, h, List.getD_eq_getElem?_getD]

theorem size_ldeRow (nLog hgt : ℕ) (fs : List GoldilocksField[X]) (rr : ℕ) :
    (ldeRow nLog hgt fs rr).size = fs.length := by
  simp [ldeRow]

section Agree

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (D : ℕ)
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal)

/-- **The layout matches the verifier's levels**: at every round `j`, the level polynomial of
the honest columns, with the verifier's weights and opening points, is the reduced opening
`rollAt j` of the model (the top polynomial at `j = 0`, the roll-in `W_{j-1}` after). -/
def LevelMatch : Prop :=
  ∀ j ≤ (pubSchedule pk.pub).length,
    lvlPoly (colPoly C₀ numAt cl (claimsOf wt) wt r c.stark) c.sched
        (claimPoints (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c))
        (levelOpenings pk.pub.sys.fri.logBlowup
          (claimShape (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c)) (pubLogMaxHeight pk.pub)
          (cumLogArity (pubSchedule pk.pub) j)) =
      rollAt (topOf pk.pub C₀ numAt L wt r
          (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).2
        (topOf pk.pub C₀ numAt L wt r
          (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).1 j

/-- **`RollInsAgree` for the shifted honest engine**: from the key-level facts (`KeyOkR`), a
schedule within the first domain, `ζ` off the base field, and the match of the layout with the
verifier's levels. -/
theorem rollInsAgree_honest2 (hk : KeyOkR C₀ pk)
    (hsum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub)
    (hζ : GoldilocksExt3.toModel c.stark.zeta ∉ (algebraMap GoldilocksField Fp3Model).range)
    (hm : LevelMatch (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L
      claimsOf wt r c) :
    RollInsAgree (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W D
      claimsOf wt r c := by
  intro t ht j hj
  have hcum : cumLogArity (pubSchedule pk.pub) j ≤ pubLogMaxHeight pk.pub :=
    (cumLogArity_le_sum _ j).trans hsum
  have hlev : ∀ o ∈ opsOf pk (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀
      numAt cl pre L W (recSc pk.pub R) D claimsOf wt r) c j,
      o ∈ openingRefs pk.pub.sys.fri.logBlowup
        (claimShape (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c)) ∧
      o.logHeight + cumLogArity (pubSchedule pk.pub) j = pubLogMaxHeight pk.pub :=
    fun o ho => Exec.HonestTensor.mem_levelOpenings ho
  have hrow : ∀ o ∈ opsOf pk (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk
      C₀ numAt cl pre L W (recSc pk.pub R) D claimsOf wt r) c j,
      openedRow (rowsOf pk (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀
          numAt cl pre L W (recSc pk.pub R) D claimsOf wt r) c t) o.batch o.matrix =
        ldeRow (pubLogMaxHeight pk.pub) (hgtOf pk.pub o.batch o.matrix)
          (colPolys C₀ numAt cl (claimsOf wt) wt r c.stark o.batch o.matrix)
          (c.indices.getD t 0 >>> (pubLogMaxHeight pk.pub - hgtOf pk.pub o.batch o.matrix)) := by
    intro o ho
    obtain ⟨hb, hjm, -, -⟩ := shape_hcls numAt cl (claimsOf wt) wt r hk pre c (hlev o ho).1
    exact openedRow_honest numAt cl (claimsOf wt) wt r hk W pre _ _ c ht hb hjm
  rw [toModel_rosAt _ _ c t hj hcum, sum_eq_eval_lvlPoly
    (colPoly C₀ numAt cl (claimsOf wt) wt r c.stark)]
  · exact congrArg (eval _) (hm j hj)
  · intro o ho col hcol
    exact (claim_hcls numAt cl (claimsOf wt) wt r hk pre c (hlev o ho).1 hcol).1
  · intro o ho col hcol
    obtain ⟨-, -, hh, hw⟩ := shape_hcls numAt cl (claimsOf wt) wt r hk pre c (hlev o ho).1
    have hN : pubLogMaxHeight pk.pub - hgtOf pk.pub o.batch o.matrix =
        cumLogArity (pubSchedule pk.pub) j := by
      have := (hlev o ho).2
      omega
    rw [hrow o ho, getD_ldeRow _ _ _ _ (hw ▸ hcol), toZMod_gOf, rowPoint_shift, hN]
    rfl
  · intro o ho col hcol hx
    obtain ⟨-, hz⟩ := claim_hcls numAt cl (claimsOf wt) wt r hk pre c (hlev o ho).1 hcol
    rcases hz with hz | ⟨g, hg, hz⟩
    · exact hζ ⟨_, (hx.trans hz)⟩
    · refine hζ ⟨DecodeZk.ldePoint (pubLogMaxHeight pk.pub) (cumLogArity (pubSchedule pk.pub) j)
        (c.indices.getD t 0) / g, ?_⟩
      have hx' := hx.trans hz
      rw [map_div₀, hx', mul_div_cancel_left₀ _
        ((map_ne_zero (algebraMap GoldilocksField Fp3Model)).mpr hg)]
  · intro o ho
    obtain ⟨-, -, -, hw⟩ := shape_hcls numAt cl (claimsOf wt) wt r hk pre c (hlev o ho).1
    rw [hrow o ho, size_ldeRow, ← hw]
    exact Array.size_ofFn


/-- **The shifted honest engine is faithful to the verifier** at the run challenges `c`, from the
key-level facts, the shape of the schedule, `ζ` off the base field, the match of the layout with
the verifier's levels and the degree of the last layer. -/
theorem friFaithful_honest2_of (hk : KeyOkR C₀ pk) (hn : pubLogMaxHeight pk.pub ≤ 32)
    (hsum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub)
    (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) (hnR : (pubSchedule pk.pub).length ≤ nR)
    (hζ : GoldilocksExt3.toModel c.stark.zeta ∉ (algebraMap GoldilocksField Fp3Model).range)
    (hm : LevelMatch (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L
      claimsOf wt r c)
    (hdeg : (layerOf2 pk.pub C₀ numAt L (recSc pk.pub R) wt r
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)
      (pubSchedule pk.pub).length).natDegree < D) :
    FriFaithful pk (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl
      pre L W (recSc pk.pub R) D claimsOf wt r) c :=
  friFaithful_honest2 pk C₀ numAt cl pre L W D claimsOf wt r c hn hsum hpos hnR
    (rollInsAgree_honest2 pk C₀ numAt cl pre L W D claimsOf wt r c hk hsum hζ hm) hdeg
end Agree

end Cryptix.CertiFRI.Zk.WholeProof
