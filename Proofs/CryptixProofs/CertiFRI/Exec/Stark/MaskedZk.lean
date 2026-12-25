import CryptixProofs.CertiFRI.Exec.Stark.ShapeZk
import CryptixProofs.CertiFRI.Exec.Stark.LookupsGeneral

/-!
# The check at `ζ` with masked intermediate lookup sums, as polynomials

With more than one active circuit, a hiding proof publishes the lookup sums between circuits
blinded by masks, and the lookup constraint of the circuit at position `pos` of `n` injects

  `δ_pos(X) = ((nextAcc - acc) - U_pos(X) + U_{pos-1}(X)) / N`

with the first-row selector, where `U_p` is mask `p` of the boundary mask matrix (the term with
`U_pos` only if `pos + 1 < n`, the one with `U_{pos-1}` only if `0 < pos`) and `N = 2 ^ k`
(`circuitOkMasked`, `maskedDeltaPoly`, `compPolyMasked`). On the trace domain the first-row
selector vanishes except at the point `1`, where it is `N`. So the circuit at position `pos`
reads the masks only through `μ_p = U_p(1)`, the same value for the circuits at `pos` and
`pos + 1`, and the masks cancel in the sum over the circuits: the total lookup sum of a shard is
`acc_last - acc_first`, as without masks.

## Contents

* `logupValues_eq_wrap`: the lookup constraints read the next row of the lookup trace, the
  selector and the boundary term only through `stage2Next + sel * delta`.
* `rowValsMasked`, `eval_compPolyMasked`: the masked constraint values at a point, and the masked
  composition polynomial at a point is their fold.
* `zetaDegreeMasked`, `natDegree_compPolyMasked_sub_le`, `fractionLE_zetaMasked`: the degree of
  `compPolyMasked - (X ^ N - 1) * quotient`, for columns of degree at most `dcol` and a boundary
  term of degree at most `dmask`, and the round of `ζ`. `zetaDegree_le_zetaDegreeMasked`: the
  bound dominates the unmasked one.
* `logup_circuit_eq_first`: the lookup sum of a circuit whose boundary term is injected on the
  first row.
* `CircCFailMasked`, `CircAFailMasked`, `CircZFailMasked`: the events of one active circuit with
  masked sums, for arbitrary columns and an arbitrary mask `U : ℕ → K[X]`.
* `maskSum`, `lookupSum_of_not_circCFailMasked`: the lookup sum of one circuit, corrected by the
  masks it reads; `lookupSum_of_forall_not_circCFailMasked`: **the masks telescope**, and the sum
  leaving the last circuit is the sum entering the first plus the lookup sum of all messages,
  for one mask shared by all circuits and any columns per circuit.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Oracle Polynomial

/-! ## The lookup constraints with any selector and boundary term -/

section Wrap

variable {F R S : Type} [CommRing R] [CommRing S]

private theorem getD_ofFnM {α : Type} [Zero α] {w : ℕ} (f : Fin w → α) (i : ℕ) :
    (Array.ofFn f).getD i 0 = if h : i < w then f ⟨i, h⟩ else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> rfl

/-- The lookup constraints read the next row of the lookup trace, the selector and the boundary
term only through `stage2Next + sel * delta`, coordinate by coordinate. -/
theorem logupValues_eq_wrap (d : ℕ) (table : Array R) (lookups : Array Lookup)
    (buf stage2 stage2Next publics delta : Array R) (sel : R) (groupSize : ℕ) :
    logupValues d table lookups buf stage2 stage2Next publics delta sel groupSize =
      logupValues d table lookups buf stage2
        (Array.ofFn (n := d) fun k => stage2Next.getD k.val 0 + sel * delta.getD k.val 0)
        publics #[] sel groupSize := by
  have hw : (Array.ofFn (n := d) fun k =>
      (Array.ofFn (n := d) fun k => stage2Next.getD k.val 0 + sel * delta.getD k.val 0).getD
          k.val 0 + sel * (#[] : Array R).getD k.val 0) =
      Array.ofFn (n := d) fun k => stage2Next.getD k.val 0 + sel * delta.getD k.val 0 := by
    congr 1
    funext k
    rw [getD_ofFnM, dite_eq_left k.isLt]
    simp
  unfold logupValues
  simp only [hw]

/-- A ring homomorphism commutes with the constraint values with any selector. -/
theorem map_constraintValsSel (φ : R →+* S) (ι : F → R) (d : ℕ) (table : Array R)
    (c : Circuit F) (v : RowValues R) (delta : Array R) (sel : R) :
    (constraintValsSel ι d table c v delta sel).map φ =
      constraintValsSel (fun a => φ (ι a)) d (table.map φ) c (mapRow φ v) (delta.map φ)
        (φ sel) := by
  rw [constraintValsSel, constraintValsSel, Array.map_append, Array.map_map, map_logupValues,
    map_sweep]
  congr 2
  funext z
  exact (getD_sweep_mapRow φ ι c.graph.nodes v z).symm

/-- The number of constraint values with any selector. -/
theorem size_constraintValsSel (ι : F → R) (d : ℕ) (table : Array R) (c : Circuit F)
    (v : RowValues R) (delta : Array R) (sel : R) :
    (constraintValsSel ι d table c v delta sel).size =
      c.graph.zeros.size + lookupGroups c.graph.lookups.size c.lookupGroupSize * d := by
  rw [constraintValsSel, Array.size_append, Array.size_map, size_logupValues]

/-- The first constraint values are the zeros of the graph. -/
theorem getD_constraintValsSel_zero (ι : F → R) (d : ℕ) (table : Array R) (c : Circuit F)
    (v : RowValues R) (delta : Array R) (sel : R) {i : ℕ} (hi : i < c.graph.zeros.size) :
    (constraintValsSel ι d table c v delta sel).getD i 0 =
      (sweep ι c.graph.nodes v).getD (c.graph.zeros.getD i 0) 0 := by
  rw [constraintValsSel, Array.getD_eq_getD_getElem?,
    Array.getElem?_append_left (by rw [Array.size_map]; exact hi), Array.getElem?_map,
    Array.getD_eq_getD_getElem? (xs := c.graph.zeros), Array.getElem?_eq_getElem hi]
  rfl

/-- The constraint values after the zeros are the lookup constraints. -/
theorem getD_constraintValsSel_logup (ι : F → R) (d : ℕ) (table : Array R) (c : Circuit F)
    (v : RowValues R) (delta : Array R) (sel : R) (i : ℕ) :
    (constraintValsSel ι d table c v delta sel).getD (c.graph.zeros.size + i) 0 =
      (logupValues d table c.graph.lookups (sweep ι c.graph.nodes v) v.stage2 v.stage2Next
        v.publics delta sel c.lookupGroupSize).getD i 0 := by
  rw [constraintValsSel, Array.getD_eq_getD_getElem?,
    Array.getElem?_append_right (by rw [Array.size_map]; exact Nat.le_add_right _ _),
    Array.size_map, Nat.add_sub_cancel_left, ← Array.getD_eq_getD_getElem?]

end Wrap

/-! ## The masked composition polynomial at a point, and its degree -/

section Degree

variable {F K : Type} [Field K]

/-- The masked constraint values of a circuit at the point `x`: the constraint values of the row
of the columns at `x`, with the boundary term `delta` evaluated at `x` and injected by the
first-row selector. -/
noncomputable def rowValsMasked (ι : F → K) (d : ℕ) (T : Array K) (c : Circuit F) (n : ℕ) (g : K)
    (cols : Columns K) (publics : Array K) (delta : Array K[X]) (x : K) : Array K :=
  constraintValsSel ι d T c (pointRow c n g cols publics x) (delta.map (eval x))
    (pointRow c n g cols publics x).isFirstRow

/-- The masked composition polynomial at a point is the fold of the masked constraint values of
the row at that point. -/
theorem eval_compPolyMasked (ι : F → K) (d : ℕ) (T : Array K) (c : Circuit F) (n : ℕ) (g : K)
    (cols : Columns K) (publics : Array K) (delta : Array K[X]) (α x : K) :
    (compPolyMasked ι d T c n g cols publics delta α).eval x =
      foldAlpha α (rowValsMasked ι d T c n g cols publics delta x) := by
  have hsel : evalRingHom x (polyRow c n g cols publics).isFirstRow =
      (pointRow c n g cols publics x).isFirstRow :=
    congrArg RowValues.isFirstRow (mapRow_eval_polyRow c n g cols publics x)
  rw [compPolyMasked, ← coe_evalRingHom, map_foldAlpha, map_constraintValsSel, hsel,
    mapRow_eval_polyRow]
  simp only [coe_evalRingHom, eval_C, Array.map_map, Function.comp_def, Array.map_id',
    rowValsMasked]

/-- **The degree bound of the masked check at `ζ`**, for a trace domain of order `n`, columns of
degree at most `dcol` and a boundary term of degree at most `dmask`: as `Circuit.zetaDegree`, with
the lookup constraints bounded by the degree `n - 1 + dmask` of the injected boundary term. -/
def zetaDegreeMasked (c : Circuit F) (n dcol dmask : ℕ) : ℕ :=
  max ((max c.lookupGroupSize 1 + 1)
      * max (maxNodeDeg dcol (n - 1) c.graph.nodes) (max dcol (n - 1 + dmask)))
    (n * c.quotientDegree + dcol)

/-- The masked bound dominates the unmasked one. -/
theorem zetaDegree_le_zetaDegreeMasked (c : Circuit F) (n dcol dmask : ℕ) :
    c.zetaDegree n dcol ≤ zetaDegreeMasked c n dcol dmask := by
  unfold Circuit.zetaDegree zetaDegreeMasked
  refine max_le_max (Nat.mul_le_mul_left _ (max_le_max le_rfl (max_le_max le_rfl ?_))) le_rfl
  omega

private theorem natDegree_getD_ofFn_leM {w dcol : ℕ} {p : Fin w → K[X]}
    (hp : ∀ j, (p j).natDegree ≤ dcol) (i : ℕ) : ((Array.ofFn p).getD i 0).natDegree ≤ dcol := by
  rw [getD_ofFnM]
  split
  · exact hp _
  · rw [natDegree_zero]
    exact Nat.zero_le _

private theorem natDegree_getD_map_CM (a : Array K) (i : ℕ) :
    ((a.map C).getD i 0).natDegree = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[i]? with
  | none => exact natDegree_zero
  | some x => exact natDegree_C x

private theorem natDegree_C_mul_X_le_oneM (g : K) : (C g * X : K[X]).natDegree ≤ 1 :=
  (natDegree_C_mul_le g X).trans natDegree_X_le

private theorem natDegree_comp_C_mul_X_leM (g : K) {p : K[X]} {dcol : ℕ}
    (hp : p.natDegree ≤ dcol) : (p.comp (C g * X)).natDegree ≤ dcol :=
  natDegree_comp_le.trans
    ((Nat.mul_le_mul hp (natDegree_C_mul_X_le_oneM g)).trans (Nat.mul_one dcol).le)

/-- The row of polynomials of columns of degree at most `dcol`. -/
theorem rowDegLE_polyRowM (c : Circuit F) (n : ℕ) (g : K) {cols : Columns K} {dcol : ℕ}
    (hcols : cols.DegLE dcol) (publics : Array K) :
    RowDegLE (polyRow c n g cols publics) dcol (n - 1) where
  preprocessed := natDegree_getD_ofFn_leM fun j => hcols.pre j.val
  preprocessedNext :=
    natDegree_getD_ofFn_leM fun j => natDegree_comp_C_mul_X_leM g (hcols.pre j.val)
  main := natDegree_getD_ofFn_leM fun j => hcols.main j.val
  mainNext := natDegree_getD_ofFn_leM fun j => natDegree_comp_C_mul_X_leM g (hcols.main j.val)
  stage2 := natDegree_getD_ofFn_leM fun j => hcols.stage2 j.val
  stage2Next :=
    natDegree_getD_ofFn_leM fun j => natDegree_comp_C_mul_X_leM g (hcols.stage2 j.val)
  publics := natDegree_getD_map_CM publics
  isFirstRow :=
    natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_X_pow_le i).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
  isLastRow := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
    refine natDegree_pow_le.trans ((Nat.mul_le_mul_left i (natDegree_C_mul_X_le_oneM g)).trans ?_)
    rw [Nat.mul_one]
    exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
  isTransition := natDegree_X_sub_C_le g⁻¹

private theorem natDegree_foldAlpha_leM (α : K) (vals : Array K[X]) {B : ℕ}
    (h : ∀ i, (vals.getD i 0).natDegree ≤ B) : (foldAlpha (C α) vals).natDegree ≤ B := by
  rw [foldAlpha_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [← C_pow, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (h i)

/-- **The degree of the lookup constraints with a polynomial boundary term.** On polynomial
inputs with constant structure constants and public values, a selector of degree at most `ds`
and a boundary term of degree at most `dδ`, and all other inputs of degree at most `E` with
`ds ≤ E` and `ds + dδ ≤ E`, every lookup constraint has degree at most
`(max groupSize 1 + 1) * E`. `natDegree_logupValues_le` is the case of a constant boundary
term. -/
theorem natDegree_logupValues_le_poly (d : ℕ) (table : Array K[X]) (lookups : Array Lookup)
    (buf stage2 stage2Next publics delta : Array K[X]) (sel : K[X])
    (groupSize E ds dδ : ℕ) (htable : ∀ i, (table.getD i 0).natDegree = 0)
    (hpublics : ∀ i, (publics.getD i 0).natDegree = 0)
    (hdelta : ∀ i, (delta.getD i 0).natDegree ≤ dδ)
    (hbuf : ∀ i, (buf.getD i 0).natDegree ≤ E) (hstage2 : ∀ i, (stage2.getD i 0).natDegree ≤ E)
    (hstage2Next : ∀ i, (stage2Next.getD i 0).natDegree ≤ E) (hsel : sel.natDegree ≤ ds)
    (hdsE : ds ≤ E) (hsum : ds + dδ ≤ E) (i : ℕ) :
    ((logupValues d table lookups buf stage2 stage2Next publics delta sel
      groupSize).getD i 0).natDegree ≤ (max groupSize 1 + 1) * E := by
  rw [logupValues_eq_wrap]
  refine natDegree_logupValues_le d table lookups buf stage2 _ publics #[] sel groupSize E htable
    hpublics (fun j => by simp) hbuf hstage2 (fun j => natDegree_getD_ofFn_leM (fun k => ?_) j)
    (hsel.trans hdsE) i
  refine (natDegree_add_le _ _).trans (max_le (hstage2Next _) ?_)
  exact natDegree_mul_le.trans ((Nat.add_le_add hsel (hdelta _)).trans hsum)

/-- The degree of every masked constraint of a circuit on the row of polynomials. -/
theorem natDegree_constraintValsSel_le (ι : F → K) (d : ℕ) (T : Array K) (c : Circuit F)
    (n : ℕ) (g : K) {cols : Columns K} {dcol dmask : ℕ} (hcols : cols.DegLE dcol)
    (publics : Array K) {delta : Array K[X]} (hdelta : ∀ i, (delta.getD i 0).natDegree ≤ dmask)
    (i : ℕ) :
    ((constraintValsSel (fun a => C (ι a)) d (T.map C) c (polyRow c n g cols publics) delta
        (polyRow c n g cols publics).isFirstRow).getD i 0).natDegree ≤
      (max c.lookupGroupSize 1 + 1)
        * max (maxNodeDeg dcol (n - 1) c.graph.nodes) (max dcol (n - 1 + dmask)) := by
  have hrow := rowDegLE_polyRowM c n g hcols publics
  have hbuf : ∀ k, ((sweep (fun a => C (ι a)) c.graph.nodes
      (polyRow c n g cols publics)).getD k 0).natDegree ≤ maxNodeDeg dcol (n - 1) c.graph.nodes :=
    natDegree_sweep_le_max _ (fun a => natDegree_C (ι a)) _ hrow
  have hcol : dcol ≤ max (maxNodeDeg dcol (n - 1) c.graph.nodes) (max dcol (n - 1 + dmask)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hsum : n - 1 + dmask ≤
      max (maxNodeDeg dcol (n - 1) c.graph.nodes) (max dcol (n - 1 + dmask)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  by_cases hi : i < c.graph.zeros.size
  · rw [getD_constraintValsSel_zero _ _ _ _ _ _ _ hi]
    exact (hbuf _).trans ((le_max_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    rw [getD_constraintValsSel_logup]
    exact natDegree_logupValues_le_poly d _ _ _ _ _ _ _ _ _ _ (n - 1) dmask
      (natDegree_getD_map_CM T) (natDegree_getD_map_CM publics) hdelta
      (fun j => (hbuf j).trans (le_max_left _ _)) (fun j => (hrow.stage2 j).trans hcol)
      (fun j => (hrow.stage2Next j).trans hcol) hrow.isFirstRow
      ((Nat.le_add_right _ _).trans hsum) hsum k

private theorem natDegree_vanishing_mul_quotientPoly_leM (e : ℕ → K) (d n chunks : ℕ)
    {cols : Columns K} {dcol : ℕ} (hcols : cols.DegLE dcol) :
    ((X ^ n - 1) * quotientPoly e d n chunks cols).natDegree ≤ n * chunks + dcol := by
  rcases Nat.eq_zero_or_pos chunks with rfl | hpos
  · rw [quotientPoly, Finset.range_zero, Finset.sum_empty, mul_zero, natDegree_zero]
    exact Nat.zero_le _
  · have hq : (quotientPoly e d n chunks cols).natDegree ≤ n * (chunks - 1) + dcol := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
      · exact (natDegree_X_pow_le _).trans
          (Nat.mul_le_mul_left n (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)))
      · exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (natDegree_C_mul_le _ _).trans (hcols.quotient _)
    have hv : (X ^ n - 1 : K[X]).natDegree ≤ n :=
      (natDegree_sub_le _ _).trans
        (max_le (natDegree_X_pow_le n) (natDegree_one.le.trans (Nat.zero_le n)))
    refine natDegree_mul_le.trans ((Nat.add_le_add hv hq).trans ?_)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [Nat.succ_sub_one, Nat.mul_succ]
    omega

/-- The degree of the polynomial the masked check at `ζ` is about. -/
theorem natDegree_compPolyMasked_sub_le (ι : F → K) (e : ℕ → K) (d : ℕ) (T : Array K)
    (c : Circuit F) {n : ℕ} (g : K) {cols : Columns K} {dcol dmask : ℕ} (hcols : cols.DegLE dcol)
    (publics : Array K) {delta : Array K[X]} (hdelta : ∀ i, (delta.getD i 0).natDegree ≤ dmask)
    (α : K) :
    (compPolyMasked ι d T c n g cols publics delta α
        - (X ^ n - 1) * quotientPoly e d n c.quotientDegree cols).natDegree
      ≤ zetaDegreeMasked c n dcol dmask := by
  refine (natDegree_sub_le _ _).trans (max_le_max ?_ ?_)
  · exact natDegree_foldAlpha_leM α _
      (natDegree_constraintValsSel_le ι d T c n g hcols publics hdelta)
  · exact natDegree_vanishing_mul_quotientPoly_leM e d n c.quotientDegree hcols

/-- **The out-of-domain point, masked.** If the masked folded constraints do not vanish at some
point of the trace domain, then for at most a fraction `zetaDegreeMasked / |K|` of the points `ζ`
the masked folded constraints at `ζ` are the vanishing polynomial times the quotient at `ζ`. -/
theorem fractionLE_zetaMasked [Fintype K] (ι : F → K) (e : ℕ → K) (d : ℕ) (T : Array K)
    (c : Circuit F) {n : ℕ} (g : K) {cols : Columns K} {dcol dmask : ℕ}
    (hcols : cols.DegLE dcol) (publics : Array K) {delta : Array K[X]}
    (hdelta : ∀ i, (delta.getD i 0).natDegree ≤ dmask) (α : K)
    (hx : ∃ x : K, x ^ n = 1 ∧ (compPolyMasked ι d T c n g cols publics delta α).eval x ≠ 0) :
    FractionLE (fun ζ : K => (compPolyMasked ι d T c n g cols publics delta α).eval ζ =
        (ζ ^ n - 1) * (quotientPoly e d n c.quotientDegree cols).eval ζ)
      (zetaDegreeMasked c n dcol dmask / Fintype.card K) := by
  obtain ⟨x, hxn, hx⟩ := hx
  have hp : compPolyMasked ι d T c n g cols publics delta α
      - (X ^ n - 1) * quotientPoly e d n c.quotientDegree cols ≠ 0 := by
    intro h0
    have h := congrArg (eval x) h0
    rw [eval_sub, eval_mul, eval_sub, eval_pow, eval_X, eval_one, hxn, sub_self, zero_mul,
      sub_zero, eval_zero] at h
    exact hx h
  refine ((fractionLE_eval_eq_zero hp).mono_left fun ζ hζ => ?_).mono_right ?_
  · rw [eval_sub, eval_mul, eval_sub, eval_pow, eval_X, eval_one, hζ, sub_self]
  · exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (natDegree_compPolyMasked_sub_le ι e d T c g hcols publics hdelta α))
      (Nat.cast_nonneg _)

/-- The boundary term of `maskedDeltaPoly` has the degree of the masks. -/
theorem natDegree_maskedDeltaPoly_le (d N : ℕ) (publics : Array K) {U : ℕ → K[X]} {dmask : ℕ}
    (hU : ∀ i, (U i).natDegree ≤ dmask) (pos n i : ℕ) :
    ((maskedDeltaPoly d N publics U pos n).getD i 0).natDegree ≤ dmask := by
  rw [maskedDeltaPoly]
  refine natDegree_getD_ofFn_leM (fun j => ?_) i
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, Nat.add_zero]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · rw [natDegree_C]; exact Nat.zero_le _
  · split
    · exact hU _
    · rw [natDegree_zero]; exact Nat.zero_le _
  · split
    · exact hU _
    · rw [natDegree_zero]; exact Nat.zero_le _

end Degree

/-! ## The lookup sum of a circuit with a first-row boundary term -/

section LogupFirst

variable {F K : Type} [Field K]

private theorem sum_map_eq_sum_rangeM {α : Type} (f : α → K) (dflt : α) (l : List α) :
    (l.map f).sum = ∑ j ∈ Finset.range l.length, f (l.getD j dflt) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    rfl

private theorem messageVal_eq_fpPolyM (β γ : K) (buf : Array K) (l : Lookup) :
    messageVal β γ buf l = β + (fpPoly (l.args.toList.map fun a => buf.getD a 0)).eval γ := by
  rw [messageVal, eval_fpPoly_eq_sum, List.length_map, Array.length_toList]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getD_eq_getD_getElem? (xs := l.args),
    Array.getElem?_eq_getElem (Finset.mem_range.mp hi)]
  rfl

private theorem lookupSum_rowM (β γ : K) (lookups : Array Lookup) (buf : Array K) :
    lookupSum β γ (lookups.toList.map fun l =>
        (buf.getD l.multiplicity 0, l.args.toList.map fun a => buf.getD a 0)) =
      ∑ j ∈ Finset.range lookups.size,
        buf.getD (lookups.getD j default).multiplicity 0 /
          messageVal β γ buf (lookups.getD j default) := by
  rw [lookupSum, List.map_map, sum_map_eq_sum_rangeM _ default, Array.length_toList]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [messageVal_eq_fpPolyM, List.getD_eq_getElem?_getD, Array.getElem?_toList,
    ← Array.getD_eq_getD_getElem?]
  rfl

private theorem lookupSum_flatMap_rangeM (β γ : K) (f : ℕ → List (K × List K)) (n : ℕ) :
    lookupSum β γ ((List.range n).flatMap f) = ∑ r ∈ Finset.range n, lookupSum β γ (f r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, lookupSum_append, ih, Finset.sum_range_succ,
      List.flatMap_singleton]

/-- **The lookup sum of a circuit with a first-row boundary term.** Let the lookup constraints of
a circuit, with the boundary term `delta r` on row `r` injected by the first-row selector, vanish
on every row of its trace domain, and no message of a row be zero for the challenges `β` and `γ`
of the public values. Then `n` times the boundary term of the first row assembles to the lookup
sum of the messages the circuit sends on its rows: on the trace domain the first-row selector is
`n` at the point `1` and zero elsewhere. -/
theorem logup_circuit_eq_first {e : ℕ → K} {d : ℕ} {T : Array K} (hT : IsTable e d T)
    (h0 : e 0 = 1) (hd : 0 < d) (ι : F → K) (c : Circuit F) {n : ℕ} {g : K}
    (hg : IsPrimitiveRoot g n) (hn : (n : K) ≠ 0) (cols : Columns K) (publics : Array K)
    (delta : ℕ → Array K)
    (hzero : ∀ r < n, ∀ i,
      (logupValues d T c.graph.lookups
        (sweep ι c.graph.nodes (pointRow c n g cols publics (g ^ r)))
        (pointRow c n g cols publics (g ^ r)).stage2
        (pointRow c n g cols publics (g ^ r)).stage2Next publics (delta r)
        (pointRow c n g cols publics (g ^ r)).isFirstRow c.lookupGroupSize).getD i 0 = 0)
    (hne : ∀ it ∈ circuitItems ι c (fun r => pointRow c n g cols publics (g ^ r)) n,
      asm e d (publics.extract 0 d)
        + (fpPoly it.2).eval (asm e d (publics.extract d (2 * d))) ≠ 0) :
    (n : K) * asm e d (delta 0) =
      lookupSum (asm e d (publics.extract 0 d)) (asm e d (publics.extract d (2 * d)))
        (circuitItems ι c (fun r => pointRow c n g cols publics (g ^ r)) n) := by
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hrow : ∀ r ∈ Finset.range n,
      asm e d (pointRow c n g cols publics (g ^ (r + 1))).stage2
          - asm e d (pointRow c n g cols publics (g ^ r)).stage2
          + (if r = 0 then (n : K) else 0) * asm e d (delta r) =
        lookupSum (asm e d (publics.extract 0 d)) (asm e d (publics.extract d (2 * d)))
          (c.graph.lookups.toList.map fun l =>
            ((sweep ι c.graph.nodes (pointRow c n g cols publics (g ^ r))).getD l.multiplicity 0,
              l.args.toList.map fun a =>
                (sweep ι c.graph.nodes (pointRow c n g cols publics (g ^ r))).getD a 0)) := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hnext : (pointRow c n g cols publics (g ^ r)).stage2Next =
        (pointRow c n g cols publics (g ^ (r + 1))).stage2 := by
      rw [pow_succ]
      rfl
    have hfirst : (pointRow c n g cols publics (g ^ r)).isFirstRow =
        if r = 0 then (n : K) else 0 := selector_first_pow hg hr'
    have h := logup_row_eq hT h0 hd c.graph.lookups
      (sweep ι c.graph.nodes (pointRow c n g cols publics (g ^ r)))
      (pointRow c n g cols publics (g ^ r)).stage2
      (pointRow c n g cols publics (g ^ r)).stage2Next publics (delta r)
      (pointRow c n g cols publics (g ^ r)).isFirstRow c.lookupGroupSize (hzero r hr') ?_
    · rw [hnext, hfirst] at h
      rw [lookupSum_rowM, ← h]
      ring
    · intro j hj
      rw [messageVal_eq_fpPolyM]
      refine hne (_, _) (List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr',
        List.mem_map.mpr ⟨c.graph.lookups.getD j default, ?_, rfl⟩⟩)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
      exact Array.getElem_mem_toList hj
  rw [circuitItems, lookupSum_flatMap_rangeM, ← Finset.sum_congr rfl hrow, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun r => asm e d (pointRow c n g cols publics (g ^ r)).stage2),
    hg.pow_eq_one, pow_zero, sub_self, zero_add, Finset.sum_eq_single 0]
  · rw [ite_eq_left rfl]
  · intro r _ hr0
    rw [ite_eq_right hr0, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn0)) hmem

end LogupFirst

/-! ## The events of one active circuit with masked sums -/

section Events

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) (sys : System F D)

/-- The boundary term of the circuit at position `p.2` of `nAct` active circuits, with masks
`U`: `maskedDeltaPoly` on the public values of the position. -/
noncomputable def maskedDeltaAt (logDegrees : Array ℕ) (β γ acc0 : K) (accs : Array K)
    (nAct : ℕ) (U : ℕ → K[X]) (p : ℕ × ℕ) : Array K[X] :=
  maskedDeltaPoly M.extData.d (2 ^ logDegrees.getD p.2 0) (shardPublics M β γ acc0 accs p.2) U
    p.2 nAct

/-- The masked constraint values of active circuit `p = (ci, pos)` at `x`, for arbitrary columns
and masks. -/
noncomputable def circRowValsMasked (logDegrees : Array ℕ) (β γ acc0 : K) (accs : Array K)
    (nAct : ℕ) (U : ℕ → K[X]) (p : ℕ × ℕ) (cols : Columns K) (x : K) : Array K :=
  rowValsMasked M.base.toModel M.extData.d M.extData.table (sys.circuits.getD p.1 default)
    (2 ^ logDegrees.getD p.2 0) (M.gen (logDegrees.getD p.2 0)) cols
    (shardPublics M β γ acc0 accs p.2) (maskedDeltaAt M logDegrees β γ acc0 accs nAct U p) x

/-- Some masked constraint value of circuit `p` is not zero on some row, for the columns `cols`
and the masks `U`. -/
def CircCFailMasked (logDegrees : Array ℕ) (β γ acc0 : K) (accs : Array K) (nAct : ℕ)
    (U : ℕ → K[X]) (p : ℕ × ℕ) (cols : Columns K) : Prop :=
  ∃ r < 2 ^ logDegrees.getD p.2 0, ∃ idx,
    (circRowValsMasked M sys logDegrees β γ acc0 accs nAct U p cols
      (M.gen (logDegrees.getD p.2 0) ^ r)).getD idx 0 ≠ 0

/-- The masked constraints of circuit `p`, folded with `α`, are not zero on some row. -/
def CircAFailMasked (logDegrees : Array ℕ) (β γ acc0 : K) (accs : Array K) (nAct : ℕ)
    (U : ℕ → K[X]) (p : ℕ × ℕ) (cols : Columns K) (α : K) : Prop :=
  ∃ r < 2 ^ logDegrees.getD p.2 0,
    foldAlpha α (circRowValsMasked M sys logDegrees β γ acc0 accs nAct U p cols
      (M.gen (logDegrees.getD p.2 0) ^ r)) ≠ 0

/-- The masked folded constraints of circuit `p` at `ζ` are not the vanishing polynomial times
the quotient at `ζ`. -/
def CircZFailMasked (logDegrees : Array ℕ) (β γ acc0 : K) (accs : Array K) (nAct : ℕ)
    (U : ℕ → K[X]) (p : ℕ × ℕ) (cols : Columns K) (α ζ : K) : Prop :=
  (compPolyMasked M.base.toModel M.extData.d M.extData.table (sys.circuits.getD p.1 default)
      (2 ^ logDegrees.getD p.2 0) (M.gen (logDegrees.getD p.2 0)) cols
      (shardPublics M β γ acc0 accs p.2)
      (maskedDeltaAt M logDegrees β γ acc0 accs nAct U p) α).eval ζ ≠
    (ζ ^ 2 ^ logDegrees.getD p.2 0 - 1) *
      (quotientPoly M.extData.basis M.extData.d (2 ^ logDegrees.getD p.2 0)
        (sys.circuits.getD p.1 default).quotientDegree cols).eval ζ

/-- Mask `p` at the point `1` of every trace domain, assembled in the basis:
`μ_p = ∑ j < d, U (p * d + j)(1) * e_j`. -/
noncomputable def maskSum (U : ℕ → K[X]) (p : ℕ) : K :=
  ∑ j ∈ Finset.range M.extData.d, (U (p * M.extData.d + j)).eval 1 * M.extData.basis j

variable {M sys}

omit [DecidableEq K] in
/-- The masked check at `ζ` reads the masked constraint values. -/
theorem eval_compPolyMasked_circ (logDegrees : Array ℕ) (β γ acc0 : K) (accs : Array K)
    (nAct : ℕ) (U : ℕ → K[X]) (p : ℕ × ℕ) (cols : Columns K) (α x : K) :
    (compPolyMasked M.base.toModel M.extData.d M.extData.table (sys.circuits.getD p.1 default)
      (2 ^ logDegrees.getD p.2 0) (M.gen (logDegrees.getD p.2 0)) cols
      (shardPublics M β γ acc0 accs p.2)
      (maskedDeltaAt M logDegrees β γ acc0 accs nAct U p) α).eval x =
      foldAlpha α (circRowValsMasked M sys logDegrees β γ acc0 accs nAct U p cols x) :=
  eval_compPolyMasked _ _ _ _ _ _ _ _ _ _ _

omit [DecidableEq K] in
private theorem getD_extractM (a : Array K) {i j k : ℕ} (hk : i + k < j) :
    (a.extract i j).getD k 0 = a.getD (i + k) 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split
  · rfl
  · next h => rw [Array.getElem?_eq_none (by omega)]

omit [DecidableEq K] in
/-- The boundary term of the first row, assembled: the difference of the published sums, minus
the mask of the circuit unless it is the last, plus the mask of the previous circuit unless it is
the first, divided by `N`. -/
theorem asm_maskedDeltaAt_one (logDegrees : Array ℕ) (β γ acc0 : K) (accs : Array K)
    (nAct : ℕ) (U : ℕ → K[X]) (p : ℕ × ℕ) :
    asm M.extData.basis M.extData.d
        ((maskedDeltaAt M logDegrees β γ acc0 accs nAct U p).map (eval 1)) =
      (accOut accs p.2 - accIn acc0 accs p.2
        - (if p.2 + 1 < nAct then maskSum M U p.2 else 0)
        + (if 0 < p.2 then maskSum M U (p.2 - 1) else 0))
        * ((2 ^ logDegrees.getD p.2 0 : ℕ) : K)⁻¹ := by
  have hout := M.extData.asm_publics_next β γ (accIn acc0 accs p.2) (accOut accs p.2)
  have hin := M.extData.asm_publics_acc β γ (accIn acc0 accs p.2) (accOut accs p.2)
  have hentry : ∀ k ∈ Finset.range M.extData.d,
      ((maskedDeltaAt M logDegrees β γ acc0 accs nAct U p).map (eval 1)).getD k 0
          * M.extData.basis k =
        ((M.extData.publics β γ (accIn acc0 accs p.2) (accOut accs p.2)).getD
            (3 * M.extData.d + k) 0
          - (M.extData.publics β γ (accIn acc0 accs p.2) (accOut accs p.2)).getD
            (2 * M.extData.d + k) 0
          - (if p.2 + 1 < nAct then (U (p.2 * M.extData.d + k)).eval 1 else 0)
          + (if 0 < p.2 then (U ((p.2 - 1) * M.extData.d + k)).eval 1 else 0))
          * ((2 ^ logDegrees.getD p.2 0 : ℕ) : K)⁻¹ * M.extData.basis k := by
    intro k hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, maskedDeltaAt, maskedDeltaPoly,
      Array.getElem?_ofFn, dite_eq_left (Finset.mem_range.mp hk), Option.map_some,
      Option.getD_some]
    split_ifs
    all_goals simp only [shardPublics, eval_mul, eval_add, eval_sub, eval_C, eval_zero]
  suffices h : asm M.extData.basis M.extData.d
      ((maskedDeltaAt M logDegrees β γ acc0 accs nAct U p).map (eval 1)) =
      (asm M.extData.basis M.extData.d
          ((M.extData.publics β γ (accIn acc0 accs p.2) (accOut accs p.2)).extract
            (3 * M.extData.d) (4 * M.extData.d))
        - asm M.extData.basis M.extData.d
          ((M.extData.publics β γ (accIn acc0 accs p.2) (accOut accs p.2)).extract
            (2 * M.extData.d) (3 * M.extData.d))
        - (if p.2 + 1 < nAct then maskSum M U p.2 else 0)
        + (if 0 < p.2 then maskSum M U (p.2 - 1) else 0))
        * ((2 ^ logDegrees.getD p.2 0 : ℕ) : K)⁻¹ by
    rw [hout, hin] at h; exact h
  rw [asm, Finset.sum_congr rfl hentry]
  unfold asm maskSum
  split_ifs <;>
    simp only [sub_mul, add_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, sub_zero, add_zero] <;>
    refine Finset.sum_congr rfl fun k hk => ?_ <;>
    rw [getD_extractM _ (by have := Finset.mem_range.mp hk; omega),
      getD_extractM _ (by have := Finset.mem_range.mp hk; omega)] <;>
    ring

end Events

/-! ## The lookup sums with masks -/

section Lookups

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] {M : StarkModel F EF K} {sys : System F D}

omit [DecidableEq K] in
private theorem rowAgree_colsPlainRowM (logDegrees : Array ℕ) (p : ℕ × ℕ) (cols : Columns K)
    (publics : Array K) (r : ℕ) :
    RowAgree
      (pointRow (sys.circuits.getD p.1 default) (2 ^ logDegrees.getD p.2 0)
        (M.gen (logDegrees.getD p.2 0)) cols publics (M.gen (logDegrees.getD p.2 0) ^ r))
      (colsPlainRow M sys logDegrees p cols r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
/-- The messages of a circuit with plain lookups are the same on rows that agree on the fixed
trace, the main trace and the selectors. -/
theorem circuitItems_congr_of_lookupsPlainM (ι : F → K) {c : Circuit F}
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

/-- **The lookup sum of one circuit with masked sums, for any columns.** If no masked constraint
of the circuit at position `p = (ci, pos)` of `nAct` fails for the columns `cols` and the masks
`U`, its lookups are plain, its trace domain exists in the field and no message it sends has a
zero denominator, then the lookup sum leaving the circuit minus the one entering it, corrected by
the masks the circuit reads (`- μ_pos` unless it is the last, `+ μ_{pos-1}` unless it is the
first), is the lookup sum of the messages read off the fixed and main columns of `cols`. -/
theorem lookupSum_of_not_circCFailMasked (h2 : (2 : K) ≠ 0) {logDegrees : Array ℕ}
    {β γ acc0 : K} {accs : Array K} {nAct : ℕ} {U : ℕ → K[X]} {p : ℕ × ℕ} {cols : Columns K}
    (hplain : (sys.circuits.getD p.1 default).LookupsPlain)
    (htwo : logDegrees.getD p.2 0 ≤ TwoAdicOps.twoAdicity (F := F))
    (h : ¬ CircCFailMasked M sys logDegrees β γ acc0 accs nAct U p cols)
    (hne : ∀ it ∈ colsItems M sys logDegrees p cols, β + (fpPoly it.2).eval γ ≠ 0) :
    accOut accs p.2 - accIn acc0 accs p.2
        - (if p.2 + 1 < nAct then maskSum M U p.2 else 0)
        + (if 0 < p.2 then maskSum M U (p.2 - 1) else 0) =
      lookupSum β γ (colsItems M sys logDegrees p cols) := by
  set k := logDegrees.getD p.2 0
  set c := sys.circuits.getD p.1 default
  have hg : IsPrimitiveRoot (M.gen k) (2 ^ k) := M.generator _ htwo
  have hn : ((2 ^ k : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ h2
  have hcirc := logup_circuit_eq_first M.extData.isTable M.extData.basis_zero M.extData.d_pos
    M.base.toModel c hg hn cols (shardPublics M β γ acc0 accs p.2)
    (fun r => (maskedDeltaAt M logDegrees β γ acc0 accs nAct U p).map (eval (M.gen k ^ r)))
  have hitems : circuitItems M.base.toModel c
      (fun r => pointRow c (2 ^ k) (M.gen k) cols (shardPublics M β γ acc0 accs p.2)
        (M.gen k ^ r)) (2 ^ k) =
      colsItems M sys logDegrees p cols :=
    circuitItems_congr_of_lookupsPlainM M.base.toModel hplain
      (fun r => rowAgree_colsPlainRowM (M := M) (sys := sys) logDegrees p cols
        (shardPublics M β γ acc0 accs p.2) r) _
  rw [show asm M.extData.basis M.extData.d
        ((shardPublics M β γ acc0 accs p.2).extract 0 M.extData.d) = β from
      M.extData.asm_publics_beta _ _ _ _,
    show asm M.extData.basis M.extData.d
        ((shardPublics M β γ acc0 accs p.2).extract M.extData.d (2 * M.extData.d)) = γ from
      M.extData.asm_publics_gamma _ _ _ _, hitems, pow_zero, asm_maskedDeltaAt_one] at hcirc
  rw [← hcirc (fun r hr i => ?_) hne, mul_comm, mul_assoc, inv_mul_cancel₀ hn, mul_one]
  by_contra hval
  refine h ⟨r, hr, c.graph.zeros.size + i, ?_⟩
  rw [circRowValsMasked, rowValsMasked, getD_constraintValsSel_logup]
  exact hval

omit [DecidableEq K] in
private theorem lookupSum_flatMap_zipIdx_genM {α : Type} (β γ : K) (a : ℕ → K)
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
private theorem accIn_size_genM (acc0 : K) (accs : Array K) :
    accIn acc0 accs accs.size = accs.back?.getD acc0 := by
  rw [accIn, Array.back?_eq_getElem?]
  split
  · next h0 =>
    rw [Array.getElem?_eq_none (by omega)]
    rfl
  · next h0 =>
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
    rfl

/-- **The masks telescope: the lookup sums of a shard with masked sums, for any columns.** Take
one mask `U`, shared by the active circuits, and one column assignment `cols p` per active
circuit `p`. If no masked constraint of any active circuit fails for its columns and `U`, the
lookups of the active circuits are plain, their trace domains exist in the field, no message has a
zero denominator and there is one lookup sum per active circuit, then the lookup sum leaving the
last active circuit is the sum entering the first plus the lookup sum of the messages read off
the fixed and main columns of the assignments: the identity of
`lookupSum_of_forall_not_circCFail`, whatever the masks. -/
theorem lookupSum_of_forall_not_circCFailMasked (h2 : (2 : K) ≠ 0) {active : Array Bool}
    {logDegrees : Array ℕ} {β γ acc0 : K} {accs : Array K} (U : ℕ → K[X])
    (cols : ℕ × ℕ → Columns K)
    (h : ∀ p ∈ (activeIndices active).zipIdx,
      ¬ CircCFailMasked M sys logDegrees β γ acc0 accs (activeIndices active).length U p (cols p))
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
  set n := (activeIndices active).length
  set b : ℕ → K := fun pos =>
    accIn acc0 accs pos - (if 0 < pos ∧ pos < n then maskSum M U (pos - 1) else 0) with hb
  have hstep : ∀ p ∈ (activeIndices active).zipIdx,
      b (p.2 + 1) - b p.2 = lookupSum β γ (colsItems M sys logDegrees p (cols p)) := by
    intro p hp
    have hpos : p.2 < n := pos_lt_of_mem_zipIdx hp
    have hcirc := lookupSum_of_not_circCFailMasked h2 (hplain p hp) (htwo p hp) (h p hp)
      fun it hit => hne it (List.mem_flatMap.mpr ⟨p, hp, hit⟩)
    rw [← hcirc, hb]
    simp only
    have hacc : accIn acc0 accs (p.2 + 1) = accOut accs p.2 := by
      rw [accIn, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, accOut]
    rw [hacc, Nat.add_sub_cancel]
    simp only [show 0 < p.2 + 1 from Nat.succ_pos _, true_and, hpos, and_true]
    split_ifs <;> ring
  have htel := lookupSum_flatMap_zipIdx_genM β γ b
    (fun p => colsItems M sys logDegrees p (cols p)) (activeIndices active) 0 hstep
  have hbn : b n = accs.back?.getD acc0 := by
    rw [hb]
    simp only [lt_irrefl, and_false, ite_false, sub_zero]
    rw [← hsize, accIn_size_genM]
  have hb0 : b 0 = acc0 := by
    rw [hb]
    simp only [lt_irrefl, false_and, ite_false, sub_zero]
    exact ite_eq_left rfl
  rw [Nat.zero_add, hbn, hb0] at htel
  exact eq_add_of_sub_eq' htel

end Lookups

end Cryptix.CertiFRI.Exec.Stark
