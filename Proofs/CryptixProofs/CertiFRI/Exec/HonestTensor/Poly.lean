import CryptixProofs.CertiFRI.Exec.HonestProver
import CryptixProofs.CertiFRI.Exec.MultiArity.TensorExec

/-!
# Completeness under tensor batching: the polynomials of the honest prover

The polynomials an honest prover commits to when the claims are batched with a
tensor schedule (`FriBatching::Tensor`), for binary and for multi-arity folding,
and their arithmetic in the model field `K`.

* `HonestTensor.claimOf o c`: the claim about column `c` of the opening group `o`.
* `HonestTensor.tensorPoly … sched j`: the polynomial the opening groups of level
  `j` reduce to. Opening group number `o` of the level enters with the image of
  its opening weight, column `c` with the image of its column weight, as the
  quotient `(P - y) / (X - z)`, read at `shift * X`:
  `Σ_o w_o Σ_c w_c ((P_c - y_{o,c}) / (X - z_o)) (shift * X)`.
  Each quotient is a polynomial because `P_c(z_o) = y_{o,c}` (`HonestStatement`).
* `toModel_reducedOpeningTensor_level`: the tensor-batched reduced opening the
  verifier computes at the query point of level `j` is the value of
  `tensorPoly … j` at the point of the query in the domain of the level, when
  the opened rows are the committed ones.
* `degree_tensorPoly_lt`, `tensorPoly_eq_zero`: the degree bound of a level,
  and vanishing of the last level when the final polynomial is a constant.
* `HonestTensor.honestPoly_degree_lt`, `HonestTensor.foldChain_eq_eval`: binary
  folding of the `tensorPoly`s with `honestPoly` of `Theory/Completeness.lean`;
  the fold chain of the model walks it.
* `HonestTensor.iterFold`, `HonestTensor.foldRowMultiM_eq_eval_iterFold`: the
  fold by `2 ^ a` with the challenges `β, β ^ 2, …, β ^ (2 ^ (a - 1))`, as `a`
  binary folds; the iterated binary fold of a row of a coset is the value of
  the iterated fold of the polynomial.
* `HonestTensor.honestPolyMulti`: the polynomial of each round under a schedule
  of arities, and its degree bound `degree_honestPolyMulti_lt`.

Nothing here is a program, and no prover is certified. The weights of the
schedule are arbitrary: no property of the tensor weights is used.
-/

namespace Cryptix.CertiFRI.Exec

open Fri Polynomial

namespace HonestTensor

/-! ## Claims of an opening group -/

/-- The claim about column `c` of the opening group `o`. -/
def claimOf (o : OpeningRef) (c : ℕ) : ClaimRef :=
  ⟨o.batch, o.matrix, c, o.logHeight, o.pointIdx, o.valueStart + c⟩

/-- The claim about a column of an opening group of the shape is a claim of the
shape. -/
theorem claimOf_mem {lb : ℕ} {shape : ClaimShape} {o : OpeningRef}
    (ho : o ∈ openingRefs lb shape) {c : ℕ} (hc : c < o.width) :
    claimOf o c ∈ claimRefs lb shape := by
  rw [← flatMap_expandOpening_openingRefs]
  exact List.mem_flatMap.mpr ⟨o, ho, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩

/-- An opening group of the shape is about a matrix of the shape, with its
log-height after the blowup and its width. -/
theorem exists_of_mem_openingRefs {lb : ℕ} {shape : ClaimShape} {o : OpeningRef}
    (ho : o ∈ openingRefs lb shape) :
    ∃ mats ms, shape[o.batch]? = some mats ∧ mats[o.matrix]? = some ms ∧
      o.logHeight = ms.logDegree + lb ∧ o.width = ms.width :=
  mem_pointRefs (mem_pointRefs_of_mem_openingRefs ho)

/-- An opening group of a level is an opening group of the shape, of the
log-height of the level. -/
theorem mem_levelOpenings {lb : ℕ} {shape : ClaimShape} {n j : ℕ} {o : OpeningRef}
    (ho : o ∈ levelOpenings lb shape n j) :
    o ∈ openingRefs lb shape ∧ o.logHeight + j = n := by
  have h := List.mem_filter.mp ho
  exact ⟨h.1, by simpa using h.2⟩

/-- No opening group is taller than the first domain. -/
theorem logHeight_le_of_mem_openingRefs {lb : ℕ} {shape : ClaimShape} {o : OpeningRef}
    (ho : o ∈ openingRefs lb shape) : o.logHeight ≤ logMaxHeight lb shape := by
  obtain ⟨mats, ms, hmats, hms, hh, -⟩ := exists_of_mem_openingRefs ho
  rw [hh]
  exact le_logMaxHeight
    (List.mem_flatten.mpr ⟨mats, List.mem_of_getElem? hmats, List.mem_of_getElem? hms⟩)

/-! ## The reduced polynomial of a level -/

section TensorPoly

variable {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K]
  (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape)
  (wf : WellFormed m params shape)

/-- **The polynomial the opening groups of level `j` reduce to** under the
tensor schedule `sched`, as a polynomial in the point of the unshifted domain of
the level: opening group number `o` of the level enters with its opening
weight, its column `c` with the column weight of `c`, as the quotient of the
claim at `shift * X`. -/
noncomputable def tensorPoly (w : Committed F K) (points values : Array EF)
    (sched : TensorSchedule EF) (j : ℕ) : K[X] :=
  ((levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape) j).zipIdx.map
    fun oo => C (m.ext.toModel (sched.openWeights.getD oo.2 0)) *
      ∑ c ∈ Finset.range oo.1.width, C (m.ext.toModel (sched.colWeights.getD c 0)) *
        (quotientPoly m w points values (claimOf oo.1 c)).comp
          (C (modelParams m params shape wf).shift * X)).sum

variable {m params shape wf}

/-- **The reduced opening of a level, for an honest statement.** If the opened
rows of a query are the committed rows at the query index `idx`, shifted to the
height of each matrix, and have the widths of their matrices, the reduced
opening the tensor-batched verifier computes at level `j` is the value of
`tensorPoly … j` at the point of the query in the domain of the level. -/
theorem toModel_reducedOpeningTensor_level {w : Committed F K} {points values : Array EF}
    (hst : HonestStatement m params shape wf w points values) (sched : TensorSchedule EF)
    {rows : Array (Array (Array F))} {idx : ℕ}
    (hidx : idx < 2 ^ logMaxHeight params.logBlowup shape)
    (hrows : ∀ o ∈ openingRefs params.logBlowup shape,
      openedRow rows o.batch o.matrix =
        w.row o.batch o.matrix (idx >>> (logMaxHeight params.logBlowup shape - o.logHeight)))
    (hsize : ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow rows o.batch o.matrix).size = o.width)
    {j : ℕ} (hj : j ≤ logMaxHeight params.logBlowup shape) :
    m.ext.toModel (reducedOpeningTensor sched
        (cosetPoint (F := F) (logMaxHeight params.logBlowup shape) j (idx >>> j))
        ((levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape) j).zipIdx.map
          fun (o, oIdx) =>
            (oIdx, points.getD o.pointIdx 0, claimedRow values o,
              openedRow rows o.batch o.matrix))) =
      (tensorPoly m params shape wf w points values sched j).eval
        (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
          ((modelParams m params shape wf).n - j) (idx >>> j)) := by
  set n := logMaxHeight params.logBlowup shape with hn
  set ops := levelOpenings params.logBlowup shape n j
  have hsz : ∀ item ∈ ops.zipIdx.map (fun (o, oIdx) =>
      (oIdx, points.getD o.pointIdx 0, claimedRow values o, openedRow rows o.batch o.matrix)),
      item.2.2.1.size = item.2.2.2.size := by
    intro item hitem
    obtain ⟨⟨o, oIdx⟩, hmem, rfl⟩ := List.mem_map.mp hitem
    have ho := (mem_levelOpenings (List.fst_mem_of_mem_zipIdx hmem)).1
    simp only [claimedRow, Array.size_ofFn]
    exact (hsize o ho).symm
  rw [toModel_reducedOpeningTensor m sched _ _ hsz, tensorPoly, eval_listSum, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun oo hoo => ?_
  obtain ⟨o, oIdx⟩ := oo
  have hlev := mem_levelOpenings (List.fst_mem_of_mem_zipIdx hoo)
  have ho := hlev.1
  have hl : o.logHeight + j = n := hlev.2
  have hx : m.ext.toModel (cosetPoint (F := F) n j (idx >>> j)) =
      (modelParams m params shape wf).shift *
        pointOfIndex (modelParams m params shape wf).ω n o.logHeight
          (idx >>> (n - o.logHeight)) := by
    rw [toModel_cosetPoint m params shape wf hj]
    have e1 : n - j = o.logHeight := by omega
    have e2 : j = n - o.logHeight := by omega
    rw [e1, ← e2]
  simp only [Function.comp_apply, eval_mul, eval_C, eval_finsetSum, eval_comp, eval_X]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun c => m.ext.toModel (sched.colWeights.getD c 0) *
      ((m.ext.toModel ((claimedRow values o).getD c 0) -
          m.base.toModel ((openedRow rows o.batch o.matrix).getD c 0)) *
        (m.ext.toModel (points.getD o.pointIdx 0) -
          m.ext.toModel (cosetPoint (F := F) n j (idx >>> j)))⁻¹)),
    claimedRow, Array.size_ofFn]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : c < o.width := Finset.mem_range.mp hc
  have hcm := claimOf_mem ho hc'
  have hlt : idx >>> (n - o.logHeight) < 2 ^ o.logHeight :=
    HonestProver.shiftRight_sub_lt hidx (logHeight_le_of_mem_openingRefs ho)
  have hrow := hst.row_eval (claimOf o c) hcm _ hlt
  have hval := hst.value (claimOf o c) hcm
  obtain ⟨p, hp, -, -, hph, -⟩ := mem_claimRefs hcm
  have hoff := hst.off_domain p (claimOf o c).pointIdx hp (idx >>> (n - o.logHeight))
  simp only [claimOf] at hrow hval hph hoff
  rw [← hph] at hoff
  have hcl : (Array.ofFn (n := o.width) fun c => values.getD (o.valueStart + c) 0).getD c 0 =
      values.getD (o.valueStart + c) 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hc', Option.getD_some]
  rw [hcl, hrows o ho, hrow, hx, ← div_eq_mul_inv]
  have e1 : (modelParams m params shape wf).n - j = o.logHeight := by
    change n - j = _
    omega
  have e2 : j = n - o.logHeight := by omega
  rw [e1, e2]
  simp only [quotientPoly, claimOf]
  rw [HonestArith.eval_quotient hval hoff]
  rfl

/-- **The degree bound of a level.** For an honest statement, `tensorPoly` of
level `j` has degree below `2 ^ (numRounds - j)` times the length of the final
polynomial, whatever the schedule. -/
theorem degree_tensorPoly_lt {w : Committed F K} {points values : Array EF}
    (hst : HonestStatement m params shape wf w points values) (sched : TensorSchedule EF)
    (j : ℕ) :
    (tensorPoly m params shape wf w points values sched j).degree <
      ((2 ^ (numRounds params shape - j) * params.finalPolyLen : ℕ) : WithBot ℕ) := by
  have hpos : 0 < 2 ^ (numRounds params shape - j) * params.finalPolyLen :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  unfold tensorPoly
  refine HonestArith.degree_list_sum_lt _ fun q hq => ?_
  obtain ⟨⟨o, oIdx⟩, hoo, rfl⟩ := List.mem_map.mp hq
  have hlev := mem_levelOpenings (List.fst_mem_of_mem_zipIdx hoo)
  refine Fold.degree_C_mul_lt _ (mem_degreeLT.mp ((degreeLT K _).sum_mem fun c hc => ?_))
  refine mem_degreeLT.mpr (Fold.degree_C_mul_lt _ (Domain.degree_comp_C_mul_X_lt ?_ _))
  have hcm := claimOf_mem hlev.1 (Finset.mem_range.mp hc)
  refine HonestArith.degree_quotient_lt
    (lt_of_lt_of_le (hst.degree _ hcm) ?_) hpos _ _
  rw [Nat.cast_le]
  change 2 ^ (o.logHeight - params.logBlowup) ≤
    2 ^ (numRounds params shape - j) * 2 ^ params.logFinalPolyLen
  rw [← pow_add]
  exact Nat.pow_le_pow_right two_pos (HonestArith.logDegree_le hlev.2)

/-- **The last level reduces to zero when the final polynomial is a constant.**
A column of that level is then the codeword of a constant, so each quotient is
zero. -/
theorem tensorPoly_eq_zero {w : Committed F K} {points values : Array EF}
    (hst : HonestStatement m params shape wf w points values) (sched : TensorSchedule EF)
    (hlfp : params.logFinalPolyLen = 0) :
    tensorPoly m params shape wf w points values sched (numRounds params shape) = 0 := by
  unfold tensorPoly
  refine List.sum_eq_zero fun q hq => ?_
  obtain ⟨⟨o, oIdx⟩, hoo, rfl⟩ := List.mem_map.mp hq
  have hlev := mem_levelOpenings (List.fst_mem_of_mem_zipIdx hoo)
  rw [Finset.sum_eq_zero, mul_zero]
  intro c hc
  have hcm := claimOf_mem hlev.1 (Finset.mem_range.mp hc)
  have h0 : o.logHeight - params.logBlowup = 0 := HonestArith.logDegree_eq_zero hlfp hlev.2
  have hdeg := hst.degree _ hcm
  change (w.poly o.batch o.matrix c).degree < ((2 ^ (o.logHeight - params.logBlowup) : ℕ) : _)
    at hdeg
  rw [h0, pow_zero, Nat.cast_one] at hdeg
  have hq : quotientPoly m w points values (claimOf o c) = 0 :=
    HonestArith.quotient_eq_zero hdeg (hst.value _ hcm)
  rw [hq, zero_comp, mul_zero]

end TensorPoly

/-! ## Binary folding -/

section Binary

variable {K : Type} [Field K]

/-- The polynomials of `honestPoly` respect the degree bounds `2 ^ (R - i) * L`
when the input polynomials do. -/
theorem honestPoly_degree_lt {Q : ℕ → K[X]} (β : ℕ → K) {R L : ℕ}
    (hQ : ∀ j ≤ R, (Q j).degree < ((2 ^ (R - j) * L : ℕ) : WithBot ℕ)) :
    ∀ i ≤ R, (honestPoly Q β i).degree < ((2 ^ (R - i) * L : ℕ) : WithBot ℕ) := by
  intro i
  induction i with
  | zero => exact hQ 0
  | succ i ih =>
    intro hi
    have h := ih (Nat.le_of_succ_le hi)
    have e : 2 ^ (R - i) * L = 2 * (2 ^ (R - (i + 1)) * L) := by
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
    rw [e] at h
    exact (degree_add_le _ _).trans_lt
      (max_lt (degree_foldPoly_lt _ h) (Fold.degree_C_mul_lt _ (hQ _ hi)))

variable (P : Compiled.Params K)

/-- The row of round `i` of the model fold chain, when the value after `i`
rounds and the sibling value are the values of `g` at the query's point of level
`i` and at the other point of its pair: the values of `g` at the points of the
indices `2 * p` and `2 * p + 1`, for `p` the row of the query. -/
theorem placeRow_eval (g : K[X]) (idx i : ℕ) :
    Compiled.placeRow (g.eval (pointOfIndex P.ω P.n (P.n - i) (idx >>> i)))
        (g.eval (pointOfIndex P.ω P.n (P.n - i) ((idx >>> i) ^^^ 1))) (idx >>> i) =
      (g.eval (pointOfIndex P.ω P.n (P.n - i) (2 * (idx >>> (i + 1)))),
        g.eval (pointOfIndex P.ω P.n (P.n - i) (2 * (idx >>> (i + 1)) + 1))) := by
  rw [Nat.shiftRight_succ]
  exact HonestArith.placeRow_eq (fun k => g.eval (pointOfIndex P.ω P.n (P.n - i) k)) (idx >>> i)

/-- **The model fold chain walks the honest polynomials.** If the reduced
opening of every level up to `i` is the value of `Q` of the level at the
query's point, and the sibling value of every round before `i` is the value of
the honest polynomial of the round at the other point of the query's pair, the
fold chain after `i` rounds is the value of `honestPoly Q β i` at the query's
point of level `i`. -/
theorem foldChain_eq_eval (Q : ℕ → K[X]) (β : ℕ → K) (ro sib : ℕ → K) (idx : ℕ) :
    ∀ i ≤ P.n,
      (∀ j ≤ i, ro j = (Q j).eval (pointOfIndex P.ω P.n (P.n - j) (idx >>> j))) →
      (∀ r < i, sib r =
        (honestPoly Q β r).eval (pointOfIndex P.ω P.n (P.n - r) ((idx >>> r) ^^^ 1))) →
      P.foldChain ro sib β idx i =
        (honestPoly Q β i).eval (pointOfIndex P.ω P.n (P.n - i) (idx >>> i)) := by
  intro i
  induction i with
  | zero => intro _ hro _; exact hro 0 le_rfl
  | succ i ih =>
    intro hi hro hsib
    have hin : i < P.n := hi
    have h2 : (2 : K) ≠ 0 := Domain.two_ne_zero_of_isPrimitiveRoot P.prim (by omega)
    have hprev := ih hin.le (fun j hj => hro j (Nat.le_succ_of_le hj))
      (fun r hr => hsib r (Nat.lt_succ_of_lt hr))
    have hrow := placeRow_eval P (honestPoly Q β i) idx i
    rw [← hprev, ← hsib i (Nat.lt_succ_self i)] at hrow
    simp only [Compiled.Params.foldChain]
    rw [hrow, hro (i + 1) le_rfl]
    dsimp only
    rw [HonestArith.pointOfIndex_two_mul_add_one_eq_neg P.prim hin,
      HonestArith.foldRow_eval h2 (β i) (HonestArith.pointOfIndex_ne_zero P.prim _ _),
      HonestArith.pointOfIndex_two_mul_sq P.prim hin]
    simp only [honestPoly, eval_add, eval_mul, eval_C]

end Binary

/-! ## Folding by `2 ^ a` -/

section Multi

variable {K : Type} [Field K]

/-- The fold by `2 ^ a` with challenge `β`, as `a` binary folds with the
challenges `β, β ^ 2, …, β ^ (2 ^ (a - 1))`. -/
noncomputable def iterFold : ℕ → K → K[X] → K[X]
  | 0, _, p => p
  | a + 1, β, p => iterFold a (β * β) (foldPoly β p)

/-- The fold by `2 ^ a` of a polynomial of degree below `2 ^ a * d` has degree
below `d`. -/
theorem degree_iterFold_lt :
    ∀ (a : ℕ) (β : K) {p : K[X]} {d : ℕ}, p.degree < ((2 ^ a * d : ℕ) : WithBot ℕ) →
      (iterFold a β p).degree < (d : WithBot ℕ)
  | 0, _, _, _, h => by simpa [iterFold] using h
  | a + 1, β, p, d, h => by
    refine degree_iterFold_lt a (β * β) (degree_foldPoly_lt β ?_)
    rwa [← mul_assoc, ← pow_succ']

/-- **The iterated binary fold of a row is the value of the iterated fold.**
If entry `r` of `evals` is the value of `G` at the point of the index
`g * 2 ^ a + r` of level `cur`, for every `r < 2 ^ a`, then `a` binary folds of
the row with the challenges `β, β ^ 2, …` give the value of `iterFold a β G` at
the point of the index `g` of level `cur + a`. -/
theorem foldRowMultiM_eq_eval_iterFold {ω : K} {n : ℕ} (hω : IsPrimitiveRoot ω (2 ^ n)) :
    ∀ (a cur g : ℕ) (β : K) (G : K[X]) (evals : Array K), cur + a ≤ n →
      (∀ r < 2 ^ a, evals.getD r 0 = G.eval (pointOfIndex ω n (n - cur) (g * 2 ^ a + r))) →
      foldRowMultiM ω n a cur g β evals =
        (iterFold a β G).eval (pointOfIndex ω n (n - (cur + a)) g)
  | 0, cur, g, β, G, evals, _, hevals => by
    simp only [foldRowMultiM, iterFold, Nat.add_zero]
    rw [hevals 0 (by norm_num), pow_zero, mul_one, Nat.add_zero]
  | a + 1, cur, g, β, G, evals, hka, hevals => by
    have h2ne : (2 : K) ≠ 0 := Domain.two_ne_zero_of_isPrimitiveRoot hω (by omega)
    unfold foldRowMultiM
    have hnext : ∀ r < 2 ^ a,
        (Array.ofFn (n := 2 ^ a) fun r : Fin (2 ^ a) =>
          foldRowM β (pointOfIndex ω n (n - cur) (2 * (g * 2 ^ a + r.val)))
            (evals.getD (2 * r.val) 0) (evals.getD (2 * r.val + 1) 0)).getD r 0 =
          (foldPoly β G).eval (pointOfIndex ω n (n - (cur + 1)) (g * 2 ^ a + r)) := by
      intro r hr
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hr, Option.getD_some]
      have hidx0 : 2 * (g * 2 ^ a + r) = g * 2 ^ (a + 1) + 2 * r := by
        rw [pow_succ]; ring
      have hidx1 : 2 * (g * 2 ^ a + r) + 1 = g * 2 ^ (a + 1) + (2 * r + 1) := by
        rw [pow_succ]; ring
      have hr0 : 2 * r < 2 ^ (a + 1) := by rw [pow_succ]; omega
      have hr1 : 2 * r + 1 < 2 ^ (a + 1) := by rw [pow_succ]; omega
      have hsub : n - cur = (n - (cur + 1)) + 1 := by omega
      have hlt : n - (cur + 1) < n := by omega
      set u := g * 2 ^ a + r
      set x := pointOfIndex ω n (n - cur) (2 * u)
      have hx_ne : x ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (hω.ne_zero (by positivity)))
      have hneg : pointOfIndex ω n (n - cur) (2 * u + 1) = -x := by
        change pointOfIndex ω n (n - cur) (2 * u + 1) = -pointOfIndex ω n (n - cur) (2 * u)
        rw [hsub, pointOfIndex_two_mul_add_one hω hlt u, pointOfIndex_two_mul]
      have hsq : x ^ 2 = pointOfIndex ω n (n - (cur + 1)) u := by
        change pointOfIndex ω n (n - cur) (2 * u) ^ 2 = pointOfIndex ω n (n - (cur + 1)) u
        rw [hsub, pointOfIndex_sq hω hlt (2 * u), Nat.mul_div_cancel_left u two_pos]
      have he0 : evals.getD (2 * r) 0 = G.eval x := by
        rw [hevals (2 * r) hr0, ← hidx0]
      have he1 : evals.getD (2 * r + 1) 0 = G.eval (-x) := by
        rw [hevals (2 * r + 1) hr1, ← hidx1, hneg]
      rw [he0, he1, ← hsq]
      have hfold_eq : foldRowM β x (G.eval x) (G.eval (-x)) = foldAt G.eval β x := by
        unfold foldRowM
        exact (foldAt_eq_interpolate h2ne G.eval β hx_ne).symm
      rw [hfold_eq]
      exact foldAt_eq_eval_foldPoly h2ne β hx_ne rfl rfl
    rw [foldRowMultiM_eq_eval_iterFold hω a (cur + 1) g (β * β) (foldPoly β G) _
      (by omega) hnext, iterFold, Nat.add_assoc, Nat.add_comm 1 a]

/-- **The polynomial of each round under a schedule of arities**: the input of
round `0`, and in round `i` the fold by `2 ^ a` (`a` the arity of the round) of
the polynomial so far, plus `β i ^ (2 ^ a)` times the input of round `i + 1`. -/
noncomputable def honestPolyMulti (arities : List ℕ) (Q : ℕ → K[X]) (β : ℕ → K) : ℕ → K[X]
  | 0 => Q 0
  | i + 1 => iterFold (arities.getD i 1) (β i) (honestPolyMulti arities Q β i) +
      C (β i ^ 2 ^ arities.getD i 1) * Q (i + 1)

/-- The polynomial of round `i` depends on the challenges of the rounds before
`i` only. -/
theorem honestPolyMulti_congr (arities : List ℕ) (Q : ℕ → K[X]) {β β' : ℕ → K} {i : ℕ}
    (h : ∀ r < i, β r = β' r) :
    honestPolyMulti arities Q β i = honestPolyMulti arities Q β' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [honestPolyMulti]
    rw [ih fun r hr => h r (Nat.lt_succ_of_lt hr), h i (Nat.lt_succ_self i)]

/-- **The degree bounds of the rounds.** If the input of every round `r` has
degree below `2 ^ (Σ a - cum r) * L`, so does the polynomial of every round. -/
theorem degree_honestPolyMulti_lt {arities : List ℕ} {Q : ℕ → K[X]} (β : ℕ → K) {L : ℕ}
    (hQ : ∀ r ≤ arities.length,
      (Q r).degree < ((2 ^ (arities.sum - cumLogArity arities r) * L : ℕ) : WithBot ℕ)) :
    ∀ i ≤ arities.length, (honestPolyMulti arities Q β i).degree <
      ((2 ^ (arities.sum - cumLogArity arities i) * L : ℕ) : WithBot ℕ) := by
  intro i
  induction i with
  | zero => exact hQ 0
  | succ i ih =>
    intro hi
    have hi' : i < arities.length := hi
    have h := ih hi'.le
    have hcum := cumLogArity_succ arities hi'
    have hle := cumLogArity_le_sum arities (i + 1)
    have hget : arities.getD i 1 = arities[i] := List.getD_eq_getElem _ _ hi'
    have e : 2 ^ (arities.sum - cumLogArity arities i) * L =
        2 ^ arities.getD i 1 * (2 ^ (arities.sum - cumLogArity arities (i + 1)) * L) := by
      rw [← mul_assoc, ← pow_add, hget]
      congr 2
      omega
    rw [e] at h
    exact (degree_add_le _ _).trans_lt
      (max_lt (degree_iterFold_lt _ _ h) (Fold.degree_C_mul_lt _ (hQ _ hi)))

end Multi

end HonestTensor

end Cryptix.CertiFRI.Exec
