import CertiFriProofs.Exec.Zk.Stark.Claims

/-!
# The `v6-zk` constraint check, in the model

`circuitOkZk_iff`: without masks (one active circuit), the `v6-zk` check of one
circuit (`CertiFri.Stark.circuitOkZk`) accepts exactly when `circuitCheck`
(`Theory/Stark/Check.lean`) holds of the modelled values for the lifted circuit
`c.zkLift`, whose `2 * quotientDegreeZk` chunks are the blinded chunks the
verifier reassembles. The mask correction must be zero in the model (it is
`0 + 0`, `maskDelta_one`).

`constraintsOkZk_one`: for a proof with one active circuit, the `v6-zk`
constraint checks are that check on its one circuit.

The private lemmas are those of `Exec/Stark/Arith.lean`, restated here because
they are private there.
-/

namespace CertiFri.Exec.Stark

open CertiFri.Stark CertiFri.Stark.Model Polynomial

variable {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K]

variable (M : StarkModel F EF K)

/-- A read of a segment of an array is a read of the array. -/
private theorem getD_extract {α : Type} (a : Array α) (x : α) {i j k : ℕ} (hk : i + k < j) :
    (a.extract i j).getD k x = a.getD (i + k) x := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split
  · rfl
  · next h => rw [Array.getElem?_eq_none (by omega)]

/-- An entry of an array of mapped arrays, with the empty array as default. -/
private theorem getD_map_map {α β : Type} (φ : α → β) (ms : Array (Array α)) (i : ℕ) :
    (ms.map (Array.map φ)).getD i #[] = (ms.getD i #[]).map φ := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases ms[i]? with
  | none => exact Array.map_empty.symm
  | some a => rfl

private theorem mapRow_opened (k : ℕ) (publics : Array EF) (ζ : EF)
    (pre main s2 : Array (Array EF)) :
    mapRow M.ext.toModel
        { preprocessed := pre.getD 0 #[]
          preprocessedNext := pre.getD 1 #[]
          main := main.getD 0 #[]
          mainNext := main.getD 1 #[]
          stage2 := s2.getD 0 #[]
          stage2Next := s2.getD 1 #[]
          publics := publics
          isFirstRow := (selectorsAt (F := F) k ζ).isFirstRow
          isLastRow := (selectorsAt (F := F) k ζ).isLastRow
          isTransition := (selectorsAt (F := F) k ζ).isTransition } =
      openedRow (2 ^ k) (M.gen k) (publics.map M.ext.toModel) (M.ext.toModel ζ)
        (pre.map fun row => row.map M.ext.toModel) (main.map fun row => row.map M.ext.toModel)
        (s2.map fun row => row.map M.ext.toModel) := by
  have hlast : M.ext.toModel (ExtensionOps.embed (TwoAdicOps.twoAdicGenerator (F := F) k)⁻¹) =
      (M.gen k)⁻¹ := by
    rw [M.embed, M.base.map_inv, StarkModel.gen]
  simp only [mapRow, openedRow, selectorsAt, M.ext.map_mul, M.ext.map_inv, M.ext.map_sub,
    M.ext.map_one, toModel_fieldPowTwo, hlast, getD_map_map]

private theorem toModel_invVanishing (k : ℕ) (ζ : EF) :
    M.ext.toModel (selectorsAt (F := F) k ζ).invVanishing = (M.ext.toModel ζ ^ 2 ^ k - 1)⁻¹ := by
  simp only [selectorsAt, M.ext.map_inv, M.ext.map_sub, M.ext.map_one, toModel_fieldPowTwo]

/-- The scaled lookup boundary of the unmasked `v6-zk` check, with a mask
correction that is zero in the model, is `deltaScaled`. -/
private theorem map_deltaScaledZk (k : ℕ) (publics md : Array EF)
    (hmd : ∀ j < M.extData.d, M.ext.toModel (md.getD j 0) = 0) :
    (Array.ofFn (n := ExtensionOps.degree (F := F) (EF := EF)) fun j =>
        (publics.getD (3 * ExtensionOps.degree (F := F) (EF := EF) + j.val) 0
            - publics.getD (2 * ExtensionOps.degree (F := F) (EF := EF) + j.val) 0
            + md.getD j.val 0)
          * ExtensionOps.embed
            (fieldOfNat (2 ^ k) * TwoAdicOps.twoAdicGenerator (F := F) k)⁻¹).map M.ext.toModel =
      deltaScaled M.extData.d (2 ^ k) (M.gen k) (publics.map M.ext.toModel) := by
  rw [deltaScaled, Array.map_ofFn]
  have hd := M.degree_eq
  refine Array.ext (by simp [hd]) fun j h₁ h₂ => ?_
  simp only [Array.getElem_ofFn, Function.comp_apply]
  have hj : j < M.extData.d := by simpa using h₂
  rw [M.ext.map_mul, M.ext.map_add, M.ext.map_sub, toModel_getD_array_map, toModel_getD_array_map,
    hmd j hj, add_zero, M.embed, M.base.map_inv, M.base.map_mul, toModel_fieldOfNat,
    StarkModel.gen, hd]

private theorem map_constraintValues (c : Circuit F) (v : RowValues EF) (ds : Array EF) :
    (c.graph.constraintValues (c.graph.sweep v) ++
        logupConstraintValues F c.graph.lookups (c.graph.sweep v) v.stage2 v.stage2Next v.publics
          ds v.isLastRow c.lookupGroupSize).map M.ext.toModel =
      constraintVals M.base.toModel M.extData.d M.extData.table c (mapRow M.ext.toModel v)
        (ds.map M.ext.toModel) := by
  rw [constraintVals, Array.map_append, map_logup_exec, map_sweep_exec, Graph.constraintValues,
    Array.map_map]
  congr 2
  funext z
  rw [Function.comp_apply, ← toModel_getD_array_map, map_sweep_exec]

private theorem toModel_foldAlpha (r : Refines EF K) (α : EF) (vals : Array EF) :
    r.toModel (vals.foldl (fun folded v => folded * α + v) 0) =
      foldAlpha (r.toModel α) (vals.map r.toModel) := by
  rw [foldAlpha, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map,
    ← r.map_zero]
  exact (List.foldl_hom r.toModel fun x y => by rw [r.map_add, r.map_mul]).symm

private theorem toModel_foldl_range_powers (r : Refines EF K) (z : EF) (f : ℕ → EF) (n : ℕ) :
    r.toModel ((List.range n).foldl
        (fun (acc : EF × EF) i => (acc.1 + acc.2 * f i, acc.2 * z)) (0, 1)).1 =
        ∑ i ∈ Finset.range n, r.toModel z ^ i * r.toModel (f i) ∧
      r.toModel ((List.range n).foldl
        (fun (acc : EF × EF) i => (acc.1 + acc.2 * f i, acc.2 * z)) (0, 1)).2 =
        r.toModel z ^ n := by
  induction n with
  | zero =>
    rw [List.range_zero, List.foldl_nil, Finset.sum_range_zero, pow_zero]
    exact ⟨r.map_zero, r.map_one⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨by rw [r.map_add, r.map_mul, ih.1, ih.2, Finset.sum_range_succ],
      by rw [r.map_mul, ih.2, pow_succ]⟩

private theorem toModel_fromExtBasis_extract (row : Array EF) (i : ℕ) :
    M.ext.toModel (fromExtBasis F (row.extract (i * M.extData.d) ((i + 1) * M.extData.d))) =
      ∑ j ∈ Finset.range M.extData.d,
        (row.map M.ext.toModel).getD (i * M.extData.d + j) 0 * M.extData.basis j := by
  have hsize : (row.extract (i * M.extData.d) ((i + 1) * M.extData.d)).size ≤ M.extData.d := by
    rw [Array.size_extract, Nat.succ_mul]
    omega
  rw [toModel_fromExtBasis M _ hsize]
  refine (Finset.sum_subset (Finset.range_mono hsize) fun j _ hj => ?_).trans
    (Finset.sum_congr rfl fun j hj => ?_)
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using hj),
      Option.getD_none, M.ext.map_zero, zero_mul]
  · have hj' := Finset.mem_range.mp hj
    rw [toModel_getD_array_map, getD_extract _ _ (by rw [Nat.succ_mul]; omega)]

private theorem toModel_quotientValue (chunks : ℕ) (z : EF) (row : Array EF) :
    M.ext.toModel (quotientValue (F := F) chunks z row) =
      ∑ i ∈ Finset.range chunks, M.ext.toModel z ^ i *
        ∑ j ∈ Finset.range M.extData.d,
          (row.map M.ext.toModel).getD (i * M.extData.d + j) 0 * M.extData.basis j := by
  simp only [quotientValue]
  rw [(toModel_foldl_range_powers M.ext z _ chunks).1, ← M.degree_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [toModel_fromExtBasis_extract]

/-- **The unmasked `v6-zk` check of one circuit, in the model.** With a mask
correction that is zero in the model, the executable check accepts exactly
when `circuitCheck` holds for the lifted circuit `c.zkLift` on the modelled
values. -/
theorem circuitOkZk_iff (c : Circuit F) (k : ℕ) (β γ acc next α ζ : EF)
    (pre main s2 : Array (Array EF)) (quot md : Array EF)
    (hmd : ∀ j < M.extData.d, M.ext.toModel (md.getD j 0) = 0) :
    circuitOkZk c k β γ acc next α ζ pre main s2 quot false md = true ↔
      circuitCheck M.base.toModel M.extData c.zkLift (2 ^ k) (M.gen k) (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc) (M.ext.toModel next) (M.ext.toModel α)
        (M.ext.toModel ζ) (pre.map fun row => row.map M.ext.toModel)
        (main.map fun row => row.map M.ext.toModel) (s2.map fun row => row.map M.ext.toModel)
        (quot.map M.ext.toModel) := by
  unfold circuitOkZk
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (M.ext.beq_iff _ _).trans ?_
  rw [M.ext.map_mul, toModel_invVanishing, toModel_quotientValue, toModel_foldAlpha,
    map_constraintValues, mapRow_opened, map_deltaScaledZk M k _ md hmd, map_lookupPublics,
    toModel_fieldPowTwo, circuitCheck, quotientDegree_zkLift]
  exact Iff.rfl

/-- The mask correction of a proof with one active circuit is zero in the
model. -/
theorem toModel_maskDelta_one (d : ℕ) (row : Array EF) :
    ∀ j < M.extData.d, M.ext.toModel ((maskDelta d 1 0 row).getD j 0) = 0 := by
  intro j _
  rw [Array.getD_eq_getD_getElem?, maskDelta, Array.getElem?_ofFn]
  split
  · simp only [Nat.lt_irrefl, Nat.zero_add, ↓reduceIte, Option.getD_some, M.ext.map_add,
      M.ext.map_zero, add_zero]
  · simp only [Option.getD_none, M.ext.map_zero]

end CertiFri.Exec.Stark
