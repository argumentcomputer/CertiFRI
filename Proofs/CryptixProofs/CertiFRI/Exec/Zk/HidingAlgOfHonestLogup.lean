import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonest
import CryptixProofs.CertiFRI.Theory.Stark.LogupHonest
import CryptixProofs.CertiFRI.Exec.Stark.Meaning

/-!
# The honest lookup trace of a batch gives `RowOk`

`HonestRowsWit.rows` asks that every row of every circuit satisfy `RowOk` at every pair `(β, γ)`
outside the bad set of the lookup messages. This file derives it from an explicit lookup trace,
for circuits whose zeros and lookups read only plain nodes (`Circuit.PlainOk`).

## The honest running sums

On row `r` of circuit `c` (of `N = 2 ^ k` rows), with the values of the nodes `buf r` read off
the main columns (`pBuf`), the running sum entering group `grp` is

  `hSum r grp = In + ∑_{r' < r} rowStep r' + ∑_{grp' < grp} groupStep r grp' - [1 < n ∧ 0 < r] T`

where `In` is the sum entering the circuit (`inAcc`) and `T = ∑_{r < N} rowStep r` the total of
the circuit (`cTotal`). The lookup trace holds the coordinates of these sums (`fp3CoordEquiv`),
and every published sum is the entering sum plus the total of its circuit. The wrap of the last
group of row `r` is the first slot of row `r + 1 mod N` plus, on `bumpRow`, the boundary term
`bdry`, whose coordinates assemble to `T`. With more than one circuit the boundary term is
injected on row `0`, so the sums of rows `1, …, N - 1` are shifted by `-T`; with one circuit it is
injected on the last row and no shift is needed (`hSum_wrap`).

## Vanishing in coordinates

Each group constraint assembles to zero (`asm_groupConstraint`, at messages that do not vanish).
All the values the constraints are computed from lie in the base field: the main and lookup
columns, the coordinates of the public values, the structure constants of the basis, the
selectors, and the fixed columns on the trace domain (a hypothesis). So every coordinate of a
group constraint lies in the base field, and the coordinates of an element of the base field
combination of `(1, Y, Y ^ 2)` that vanishes are zero.

## Contents

* `pBuf`, `cTotal`, `hSum`: the node values of a plain row and the honest running sums.
* `LogupHonestWit`: the stage-2 columns of a witness hold the honest sums and the published sums
  chain the totals of the circuits, at every `(β, γ)` outside the bad set.
* `rowOk_of_logup`: one row satisfies `RowOk`, for every value of the published sums.
* `honestRowsWit_of_logup`: **the honest witness**, from a witness with the honest lookup trace
  whose plain rows satisfy the zeros of the graphs.
* `wholeRel_of_logup`: `wholeRel` for such a witness.
* `logupWit`: **the constructed witness** of main columns `t0`: the lookup trace interpolates the
  coordinates of the honest sums on the trace domain (`domInterp`), and published sum `p` is the
  entering sum plus the totals of circuits `0, …, p` (`honestAccs`).
* `honestRowsWit_logupWit`, `wholeRel_of_logupWit`: the constructed witness is honest, when the
  plain rows of `t0` satisfy the zeros, every circuit but the last publishes its sum
  (`P + 1 = n`) and the totals of all the circuits balance against `acc β γ` wherever no message
  vanishes.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingProver
open Polynomial

variable {n w S P R : ℕ}

/-! ## The base field inside the model extension -/

section Base

/-- The base field, as a subfield of the model extension. -/
noncomputable abbrev baseK : Subfield Fp3Model := (algebraMap GoldilocksField Fp3Model).fieldRange

theorem algebraMap_mem_baseK (x : GoldilocksField) :
    algebraMap GoldilocksField Fp3Model x ∈ baseK :=
  RingHom.mem_fieldRange.mpr ⟨x, rfl⟩

/-- Coordinate `k` of `y`, embedded, is the coordinate of the extension data. -/
theorem algebraMap_fp3CoordEquiv (y : Fp3Model) (k : Fin 3) :
    algebraMap GoldilocksField Fp3Model (fp3CoordEquiv y k) = Fp3Model.coord y k.val := by
  fin_cases k <;> rfl

/-- Three values with the coordinates of `y` assemble to `y`. -/
theorem sum_coord3 (f : ℕ → Fp3Model) (y : Fp3Model)
    (h : ∀ k (hk : k < 3), f k = algebraMap GoldilocksField Fp3Model (fp3CoordEquiv y ⟨k, hk⟩)) :
    ∑ k ∈ Finset.range 3, f k * Fp3Model.basis k = y := by
  rw [← Fp3Model.extData.sum_coord y]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_range.mp hk), algebraMap_fp3CoordEquiv]
  rfl

/-- **The basis `(1, Y, Y ^ 2)` is independent over the base field.** -/
theorem eq_zero_of_sum_basis (a : ℕ → Fp3Model) (ha : ∀ k, a k ∈ baseK)
    (hsum : ∑ k ∈ Finset.range 3, a k * Fp3Model.basis k = 0) : ∀ k < 3, a k = 0 := by
  have hmem : ∀ k, ∃ b, a k = Fp3Model.embed b := fun k => by
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp (ha k)
    exact ⟨x, hx.symm⟩
  obtain ⟨b0, h0⟩ := hmem 0
  obtain ⟨b1, h1⟩ := hmem 1
  obtain ⟨b2, h2⟩ := hmem 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2] at hsum
  have e : Fp3Model.embed b0 * Fp3Model.basis 0 + Fp3Model.embed b1 * Fp3Model.basis 1 +
      Fp3Model.embed b2 * Fp3Model.basis 2 = ⟨b0, b1, b2⟩ := by
    ext <;> simp [Fp3Model.basis, Fp3Model.embed, Fp3Model.xElem]
  rw [e] at hsum
  have hb := congrArg (fun y : Fp3Model => (y.c0, y.c1, y.c2)) hsum
  simp only [Prod.mk.injEq] at hb
  intro k hk
  interval_cases k
  · rw [h0, hb.1]; rfl
  · rw [h1, hb.2.1]; rfl
  · rw [h2, hb.2.2]; rfl

/-- The coordinates of a tuple over the base field that assembles to zero are zero. -/
theorem getD_eq_zero_of_asm (C : Array Fp3Model) (hC : ∀ k, C.getD k 0 ∈ baseK)
    (hsum : asm Fp3Model.basis 3 C = 0) {k : ℕ} (hk : k < 3) : C.getD k 0 = 0 :=
  eq_zero_of_sum_basis (fun k => C.getD k 0) hC hsum k hk

/-- The structure constants of the basis are those of the extension data. -/
theorem tableK_eq : tableK = Fp3Model.extData.table :=
  map_basisTable GoldilocksExt3.starkModel

theorem isTable_tableK : IsTable Fp3Model.basis 3 tableK := by
  rw [tableK_eq]
  exact Fp3Model.extData.isTable

/-- Every entry of the array lies in the base field. -/
def ArrB (a : Array Fp3Model) : Prop := ∀ x ∈ a, x ∈ baseK

theorem ArrB.getD_mem {a : Array Fp3Model} (h : ArrB a) (i : ℕ) : a.getD i 0 ∈ baseK := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hi : i < a.size
  · rw [Array.getElem?_eq_getElem hi, Option.getD_some]
    exact h _ (Array.getElem_mem hi)
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    exact zero_mem _

theorem arrB_map {α : Type} {a : Array α} {φ : α → Fp3Model} (h : ∀ x ∈ a, φ x ∈ baseK) :
    ArrB (a.map φ) := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hy
  exact h x hx

theorem arrB_ofFn {m : ℕ} {f : Fin m → Fp3Model} (h : ∀ j, f j ∈ baseK) :
    ArrB (Array.ofFn f) := fun y hy => by
  obtain ⟨j, rfl⟩ := Array.mem_ofFn.mp hy
  exact h j

theorem arrB_empty : ArrB #[] := fun _ hy => absurd hy (by simp)

/-- An array over the base field is the image of an array of the base field. -/
theorem ArrB.lift {a : Array Fp3Model} (h : ArrB a) :
    ∃ b : Array baseK, b.map baseK.subtype = a := by
  refine ⟨Array.ofFn fun i : Fin a.size => ⟨a[i], h _ (Array.getElem_mem i.2)⟩, ?_⟩
  refine Array.ext (by simp) fun i h1 h2 => ?_
  simp

/-- Every value of the row lies in the base field. -/
structure RowB (v : RowValues Fp3Model) : Prop where
  pre : ArrB v.preprocessed
  preN : ArrB v.preprocessedNext
  main : ArrB v.main
  mainN : ArrB v.mainNext
  s2 : ArrB v.stage2
  s2N : ArrB v.stage2Next
  pubs : ArrB v.publics
  first : v.isFirstRow ∈ baseK
  last : v.isLastRow ∈ baseK
  trans : v.isTransition ∈ baseK

/-- A row over the base field is the image of a row of the base field. -/
theorem RowB.lift {v : RowValues Fp3Model} (h : RowB v) :
    ∃ u : RowValues baseK, mapRow baseK.subtype u = v := by
  obtain ⟨b1, e1⟩ := h.pre.lift
  obtain ⟨b2, e2⟩ := h.preN.lift
  obtain ⟨b3, e3⟩ := h.main.lift
  obtain ⟨b4, e4⟩ := h.mainN.lift
  obtain ⟨b5, e5⟩ := h.s2.lift
  obtain ⟨b6, e6⟩ := h.s2N.lift
  obtain ⟨b7, e7⟩ := h.pubs.lift
  refine ⟨⟨b1, b2, b3, b4, b5, b6, b7, ⟨_, h.first⟩, ⟨_, h.last⟩, ⟨_, h.trans⟩⟩, ?_⟩
  cases v
  simp only [mapRow, e1, e2, e3, e4, e5, e6, e7]
  rfl

/-- The values of the nodes on a row over the base field lie in the base field. -/
theorem sweep_mem (nodes : Array (Node Goldilocks)) {v : RowValues Fp3Model} (hv : RowB v)
    (i : ℕ) : (sweep ιK nodes v).getD i 0 ∈ baseK := by
  obtain ⟨u, rfl⟩ := hv.lift
  have h : (sweep ιK nodes (mapRow baseK.subtype u)).getD i 0 = _ :=
    getD_sweep_mapRow baseK.subtype
      (fun a => (⟨ιK a, algebraMap_mem_baseK _⟩ : baseK)) nodes u i
  rw [h]
  exact SetLike.coe_mem _

/-- The lookup constraints of values over the base field lie in the base field. -/
theorem logupValues_mem (L : Array Lookup) {T buf s2 s2n pubs δ : Array Fp3Model}
    {sel : Fp3Model} (hT : ArrB T) (hbuf : ArrB buf) (hs2 : ArrB s2) (hs2n : ArrB s2n)
    (hpubs : ArrB pubs) (hδ : ArrB δ) (hsel : sel ∈ baseK) (gs i : ℕ) :
    (logupValues 3 T L buf s2 s2n pubs δ sel gs).getD i 0 ∈ baseK := by
  obtain ⟨T', rfl⟩ := hT.lift
  obtain ⟨buf', rfl⟩ := hbuf.lift
  obtain ⟨s2', rfl⟩ := hs2.lift
  obtain ⟨s2n', rfl⟩ := hs2n.lift
  obtain ⟨pubs', rfl⟩ := hpubs.lift
  obtain ⟨δ', rfl⟩ := hδ.lift
  obtain ⟨sel', rfl⟩ : ∃ s : baseK, baseK.subtype s = sel := ⟨⟨sel, hsel⟩, rfl⟩
  rw [← map_logupValues, getD_map_hom]
  exact SetLike.coe_mem _

theorem arrB_tableK : ArrB tableK := by
  have hc : ∀ (y : Fp3Model) (m : ℕ), Fp3Model.coord y m ∈ baseK := fun y m => by
    match m with
    | 0 => exact algebraMap_mem_baseK _
    | 1 => exact algebraMap_mem_baseK _
    | 2 => exact algebraMap_mem_baseK _
    | _ + 3 => exact zero_mem _
  rw [tableK_eq]
  exact arrB_ofFn fun t => hc _ _

end Base

/-! ## Arrays -/

section Arrays

/-- A read of an array given by a function, inside the array. -/
theorem getD_ofFnK {α : Type} [Zero α] {m : ℕ} (f : Fin m → α) {k : ℕ} (hk : k < m) :
    (Array.ofFn f).getD k 0 = f ⟨k, hk⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hk]
  rfl

/-- A read outside an array is zero. -/
theorem getD_eq_zero_of_size_le {a : Array Fp3Model} {i : ℕ} (hi : a.size ≤ i) :
    a.getD i 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hi]
  rfl

/-- A read of a segment of an array is a read of the array. -/
theorem getD_extractK (a : Array Fp3Model) {i j k : ℕ} (hk : i + k < j) :
    (a.extract i j).getD k 0 = a.getD (i + k) 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split
  · rfl
  · next h => rw [Array.getElem?_eq_none (by omega)]

/-- An entry of a mapped segment of an array. -/
theorem getD_map_extractK {α β : Type} [Inhabited α] (f : α → β) (a : Array α)
    (s t j : ℕ) (x : β) (hj : j < min t a.size - s) :
    ((a.extract s t).map f).getD j x = f (a.getD (s + j) default) := by
  have hlt : s + j < a.size := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_extract, ite_eq_left hj,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
  rfl

/-- A read of an array of lookups inside it is one of its lookups. -/
theorem getD_mem_lookups {a : Array Lookup} {i : ℕ} (hi : i < a.size) :
    a.getD i default ∈ a := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  exact Array.getElem_mem hi

/-- With the denominators cleared: `(∏_j m_j) * ∑_j c_j / m_j` is
`∑_j c_j * ∏_{i ≠ j} m_i` when no `m_j` is zero. -/
theorem prod_mul_sum_div' {ι K : Type} [Field K] [DecidableEq ι] (s : Finset ι) (m c : ι → K)
    (hm : ∀ j ∈ s, m j ≠ 0) :
    (∏ j ∈ s, m j) * ∑ j ∈ s, c j / m j = ∑ j ∈ s, c j * ∏ i ∈ s.erase j, m i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_prod_erase s m hj]
  field_simp [hm j hj]

end Arrays

/-! ## The constraint of a group, from the running sums -/

section Core

/-- **The lookup constraints of a row vanish** when the lookup trace holds running sums `s` that
grow by `groupStep` over each group, the wrap holds the sum after the last group, the messages
read the values `buf'`, no message vanishes, and every coordinate lies in the base field. -/
theorem logupValues_eq_zero_of_sums (L : Array Lookup) (gs : ℕ)
    (buf buf' stage2 wrap pubs : Array Fp3Model) (β γ : Fp3Model) (s : ℕ → Fp3Model)
    (hβ : asm Fp3Model.basis 3 (pubs.extract 0 3) = β)
    (hγ : asm Fp3Model.basis 3 (pubs.extract 3 (2 * 3)) = γ)
    (hvals : ∀ l ∈ L, buf.getD l.multiplicity 0 = buf'.getD l.multiplicity 0 ∧
      messageVal β γ buf l = messageVal β γ buf' l)
    (hne : ∀ l ∈ L, messageVal β γ buf' l ≠ 0)
    (hs2 : ∀ grp < lookupGroups L.size gs,
      ∑ k ∈ Finset.range 3, stage2.getD (grp * 3 + k) 0 * Fp3Model.basis k = s grp)
    (hwrap : ∑ k ∈ Finset.range 3, wrap.getD k 0 * Fp3Model.basis k =
      s (lookupGroups L.size gs))
    (hstep : ∀ grp < lookupGroups L.size gs,
      s (grp + 1) = s grp + groupStep β γ buf' L gs grp)
    (hmem : ∀ i, (logupValues 3 tableK L buf stage2 wrap pubs #[] 0 gs).getD i 0 ∈ baseK)
    (i : ℕ) : (logupValues 3 tableK L buf stage2 wrap pubs #[] 0 gs).getD i 0 = 0 := by
  set G := lookupGroups L.size gs with hG
  have hT := isTable_tableK
  have h0 : Fp3Model.basis 0 = 1 := rfl
  by_cases hi : i < G * 3
  swap
  · exact getD_eq_zero_of_size_le (by rw [size_logupValues, ← hG]; omega)
  obtain ⟨grp, k, hk, rfl⟩ : ∃ grp k, k < 3 ∧ i = grp * 3 + k :=
    ⟨i / 3, i % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have hgrp : grp < G := by omega
  have hval := fun k' (hk' : k' < 3) =>
    getD_logupValues 3 tableK L buf stage2 wrap pubs #[] 0 gs hgrp hk'
  rw [hval k hk]
  set sz := max gs 1 with hsz
  set M := min ((grp + 1) * sz) L.size - grp * sz with hM
  have hlk : ∀ j < M, L.getD (grp * sz + j) default ∈ L := fun j hj =>
    getD_mem_lookups (by omega)
  refine getD_eq_zero_of_asm _ (fun k' => ?_) ?_ hk
  · by_cases hk' : k' < 3
    · rw [← hval k' hk']
      exact hmem _
    · rw [getD_eq_zero_of_size_le (by rw [size_groupConstraint]; omega)]
      exact zero_mem _
  · have hmsg : ∀ j ∈ Finset.range M, asm Fp3Model.basis 3
        (((L.extract (grp * sz) ((grp + 1) * sz)).map (lookupMessage 3 tableK
          (pubs.extract 0 3) (pubs.extract 3 (2 * 3)) buf)).getD j #[]) =
        messageVal β γ buf' (L.getD (grp * sz + j) default) := by
      intro j hj
      rw [getD_map_extractK _ _ _ _ _ _ (Finset.mem_range.mp hj),
        asm_lookupMessage hT h0 (by norm_num), hβ, hγ,
        ← (hvals _ (hlk j (Finset.mem_range.mp hj))).2]
      rfl
    have hmult : ∀ j ∈ Finset.range M,
        ((L.extract (grp * sz) ((grp + 1) * sz)).map fun lookup =>
          buf.getD lookup.multiplicity 0).getD j 0 =
        buf'.getD (L.getD (grp * sz + j) default).multiplicity 0 := by
      intro j hj
      rw [getD_map_extractK _ _ _ _ _ _ (Finset.mem_range.mp hj)]
      exact (hvals _ (hlk j (Finset.mem_range.mp hj))).1
    have hdiff : asm Fp3Model.basis 3 (Array.ofFn (n := 3) fun k =>
        (if grp + 1 < G then stage2.getD ((grp + 1) * 3 + k.val) 0
          else (Array.ofFn (n := 3) fun k =>
            wrap.getD k.val 0 + 0 * (#[] : Array Fp3Model).getD k.val 0).getD k.val 0)
          - stage2.getD (grp * 3 + k.val) 0) =
        groupStep β γ buf' L gs grp := by
      rw [asm_ofFn fun k => (if grp + 1 < G then stage2.getD ((grp + 1) * 3 + k) 0
          else (Array.ofFn (n := 3) fun k =>
            wrap.getD k.val 0 + 0 * (#[] : Array Fp3Model).getD k.val 0).getD k 0)
          - stage2.getD (grp * 3 + k) 0]
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hs2 grp hgrp]
      by_cases hlt : grp + 1 < G
      · simp only [ite_eq_left hlt]
        rw [hs2 _ hlt, hstep grp hgrp]
        ring
      · simp only [ite_eq_right hlt]
        have hgG : grp + 1 = G := by omega
        have hw : ∑ k ∈ Finset.range 3, (Array.ofFn (n := 3) fun k =>
            wrap.getD k.val 0 + 0 * (#[] : Array Fp3Model).getD k.val 0).getD k 0 *
              Fp3Model.basis k = s G := by
          rw [← hwrap]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [getD_ofFnK _ (Finset.mem_range.mp hk), zero_mul, add_zero]
        rw [hw, ← hgG, hstep grp hgrp]
        ring
    rw [asm_groupConstraint hT h0 (by norm_num), Array.size_map, Array.size_extract, hdiff,
      Finset.prod_congr rfl hmsg]
    rw [Finset.sum_congr rfl fun j hj => by
      rw [hmult j hj, Finset.prod_congr rfl fun i hi => hmsg i (Finset.mem_of_mem_erase hi)]]
    rw [← hM]
    unfold groupStep
    rw [← hsz, ← hM, prod_mul_sum_div' _ _ _ fun j hj =>
      hne _ (hlk j (Finset.mem_range.mp hj)), _root_.sub_self]

/-- An array whose reads lie in the base field is over the base field. -/
theorem arrB_of_getD {a : Array Fp3Model} (h : ∀ i, a.getD i 0 ∈ baseK) : ArrB a := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  have := h i
  rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at this

end Core

/-! ## The rows of a circuit -/

section Rows

variable (circ : Circuit Goldilocks) (k : ℕ) (cl : ColLayout w) (fixed : ℕ → Fp3Model[X])

/-- Slot `j` of the lookup trace of a row is the current value of the column at `j`. -/
theorem getD_rowAt_stage2 (pubs : Array (NPoly w P)) (x : GoldilocksField)
    (cur nxt : Fin w → GoldilocksField) {j : ℕ} {i : Fin w} (h : cl.stage2[j]? = some i) :
    (rowAt circ k cl fixed pubs x cur nxt).stage2.getD j 0 =
      algebraMap GoldilocksField Fp3Model (cur i) := by
  simp only [rowAt, mapRow, numRow, getD_map_hom]
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, h]
  exact evAt_colVar x cur nxt 0 i

/-- Slot `j` of the next lookup trace of a row is the next value of the column at `j`. -/
theorem getD_rowAt_stage2Next (pubs : Array (NPoly w P)) (x : GoldilocksField)
    (cur nxt : Fin w → GoldilocksField) {j : ℕ} {i : Fin w} (h : cl.stage2[j]? = some i) :
    (rowAt circ k cl fixed pubs x cur nxt).stage2Next.getD j 0 =
      algebraMap GoldilocksField Fp3Model (nxt i) := by
  simp only [rowAt, mapRow, numRow, getD_map_hom]
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, h]
  exact evAt_nextVar x cur nxt 0 i

/-- Two rows at the same point with the same main values agree, whatever their public values and
lookup traces. -/
theorem rowAgree_rowAt (pubs pubs' : Array (NPoly w P)) (x : GoldilocksField)
    {cur nxt cur' nxt' : Fin w → GoldilocksField}
    (h : ∀ i ∈ cl.main, cur i = cur' i ∧ nxt i = nxt' i) :
    RowAgree (rowAt circ k cl fixed pubs x cur nxt) (rowAt circ k cl fixed pubs' x cur' nxt') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rowAt, mapRow, numRow, Array.map_ofFn, Function.comp_def, evAt_C,
      List.map_toArray, List.map_map, evAt_colVar, evAt_nextVar]
  · exact congrArg List.toArray (List.map_congr_left fun i hi => by rw [(h i hi).1])
  · exact congrArg List.toArray (List.map_congr_left fun i hi => by rw [(h i hi).2])

/-- **Every value of a row lies in the base field** when the fixed columns take base values on the
trace domain. -/
theorem rowB_rowAt (β γ acc0 : Fp3Model) (A : Fin P → Fp3Model) (pos r : ℕ)
    (cur nxt : Fin w → GoldilocksField)
    (hfix : ∀ j m,
      (fixed j).eval (algebraMap GoldilocksField Fp3Model (twoAdicGen k ^ m)) ∈ baseK) :
    RowB (rowAt circ k cl fixed (numPublics β γ acc0 A pos) (twoAdicGen k ^ r) cur nxt) := by
  have hι := algebraMap_mem_baseK
  refine ⟨arrB_map ?_, arrB_map ?_, arrB_map ?_, arrB_map ?_, arrB_map ?_, arrB_map ?_,
    arrB_map ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, rfl⟩ := Array.mem_ofFn.mp hy
    rw [evAt_C]
    exact hfix _ r
  · intro y hy
    obtain ⟨j, rfl⟩ := Array.mem_ofFn.mp hy
    rw [evAt_C, eval_comp, eval_mul, eval_C, eval_X, ← map_mul, ← pow_succ']
    exact hfix _ (r + 1)
  · intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hy)
    rw [evAt_colVar]
    exact hι _
  · intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hy)
    rw [evAt_nextVar]
    exact hι _
  · intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hy)
    rw [evAt_colVar]
    exact hι _
  · intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hy)
    rw [evAt_nextVar]
    exact hι _
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hy)
    rw [evAt_kC]
    obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp ha
    simp only [coordsK, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> exact hι _
  · show evAt _ cur nxt 0 (MvPolynomial.C _) ∈ baseK
    rw [evAt_C, eval_finsetSum]
    exact sum_mem fun i _ => by rw [eval_pow, eval_X]; exact pow_mem (hι _) _
  · show evAt _ cur nxt 0 (MvPolynomial.C _) ∈ baseK
    rw [evAt_C, eval_mul, eval_C, eval_finsetSum]
    refine mul_mem (hι _) (sum_mem fun i _ => ?_)
    rw [eval_pow, eval_mul, eval_C, eval_X]
    exact pow_mem (mul_mem (hι _) (hι _)) _
  · show evAt _ cur nxt 0 (MvPolynomial.C _) ∈ baseK
    rw [evAt_C, eval_sub, eval_X, eval_C]
    exact sub_mem (hι _) (inv_mem (hι _))

theorem numPublics_getD_beta (β γ acc0 : Fp3Model) (A : Fin P → Fp3Model) (pos : ℕ) (j : Fin 3) :
    (numPublics (w := w) β γ acc0 A pos).getD j.val 0 = kC ((coordsK β).getD j.val 0) := by
  fin_cases j <;> rfl

theorem numPublics_getD_gamma (β γ acc0 : Fp3Model) (A : Fin P → Fp3Model) (pos : ℕ)
    (j : Fin 3) :
    (numPublics (w := w) β γ acc0 A pos).getD (3 + j.val) 0 = kC ((coordsK γ).getD j.val 0) := by
  fin_cases j <;> rfl

/-- The public values of a row hold the coordinates of `β`. -/
theorem asm_publics_beta (β γ acc0 : Fp3Model) (A : Fin P → Fp3Model) (pos : ℕ)
    (x : GoldilocksField) (cur nxt : Fin w → GoldilocksField) :
    asm Fp3Model.basis 3
      ((rowAt circ k cl fixed (numPublics β γ acc0 A pos) x cur nxt).publics.extract 0 3) = β := by
  unfold asm
  refine sum_coord3 _ β fun kk hk => ?_
  rw [getD_extractK _ (by omega), Nat.zero_add]
  show ((numPublics (w := w) β γ acc0 A pos).map (evAt x cur nxt 0)).getD kk 0 = _
  rw [getD_map_hom, numPublics_getD_beta β γ acc0 A pos ⟨kk, hk⟩, evAt_kC,
    coordsK_getD β ⟨kk, hk⟩]

/-- The public values of a row hold the coordinates of `γ`. -/
theorem asm_publics_gamma (β γ acc0 : Fp3Model) (A : Fin P → Fp3Model) (pos : ℕ)
    (x : GoldilocksField) (cur nxt : Fin w → GoldilocksField) :
    asm Fp3Model.basis 3
      ((rowAt circ k cl fixed (numPublics β γ acc0 A pos) x cur nxt).publics.extract 3 (2 * 3)) =
        γ := by
  unfold asm
  refine sum_coord3 _ γ fun kk hk => ?_
  rw [getD_extractK _ (by omega)]
  show ((numPublics (w := w) β γ acc0 A pos).map (evAt x cur nxt 0)).getD (3 + kk) 0 = _
  rw [getD_map_hom, numPublics_getD_gamma β γ acc0 A pos ⟨kk, hk⟩, evAt_kC,
    coordsK_getD γ ⟨kk, hk⟩]

end Rows

/-! ## The honest running sums -/

section Sums

/-- The values of the nodes on row `r` of circuit `c` with the columns `t`, without public values:
the row of `lookupArgs`. -/
noncomputable def pBuf (D : NumData n w) (t : Fin n → Fin w → GoldilocksField[X]) (c : Fin n)
    (r : ℕ) : Array Fp3Model :=
  sweep ιK (D.circ c).graph.nodes
    (rowAt (P := P) (D.circ c) (D.k c) (D.cl c) (D.fixed c) #[] (twoAdicGen (D.k c) ^ r)
      (fun i => (t c i).eval (twoAdicGen (D.k c) ^ r))
      (fun i => (t c i).eval (twoAdicGen (D.k c) ^ (r + 1))))

/-- The lookup sum of all the rows of circuit `c`. -/
noncomputable def cTotal (D : NumData n w) (t : Fin n → Fin w → GoldilocksField[X])
    (β γ : Fp3Model) (c : Fin n) : Fp3Model :=
  ∑ r ∈ Finset.range (2 ^ D.k c), rowStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups

/-- The honest running sum entering group `grp` on row `r` of circuit `c`, from the entering sum
`In`: shifted by the total of the circuit on the rows after the first when there is more than one
circuit. -/
noncomputable def hSum (D : NumData n w) (t : Fin n → Fin w → GoldilocksField[X])
    (β γ In : Fp3Model) (c : Fin n) (r grp : ℕ) : Fp3Model :=
  In + ∑ r' ∈ Finset.range r, rowStep β γ (pBuf (P := P) D t c r') (D.circ c).graph.lookups
    + ∑ grp' ∈ Finset.range grp, groupStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups
        (D.circ c).lookupGroupSize grp'
    - if 1 < n ∧ 0 < r then cTotal (P := P) D t β γ c else 0

variable (D : NumData n w) (t : Fin n → Fin w → GoldilocksField[X]) (β γ In : Fp3Model)
  (c : Fin n)

theorem hSum_succ (r grp : ℕ) :
    hSum (P := P) D t β γ In c r (grp + 1) = hSum (P := P) D t β γ In c r grp +
      groupStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups
        (D.circ c).lookupGroupSize grp := by
  unfold hSum
  rw [Finset.sum_range_succ]
  ring

/-- After all the groups the running sum has grown by the step of the row. -/
theorem hSum_groups (r : ℕ) :
    hSum (P := P) D t β γ In c r
        (lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize) =
      hSum (P := P) D t β γ In c r 0 +
        rowStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups := by
  unfold hSum
  rw [sum_groupStep, Finset.range_zero, Finset.sum_empty]
  ring

/-- **The wrap**: the running sum entering row `r + 1 mod N`, plus the total on `bumpRow`, is the
sum leaving row `r`. -/
theorem hSum_wrap {r : ℕ} (hr : r < 2 ^ D.k c) :
    hSum (P := P) D t β γ In c ((r + 1) % 2 ^ D.k c) 0 +
        (if r = bumpRow n (2 ^ D.k c) then cTotal (P := P) D t β γ c else 0) =
      hSum (P := P) D t β γ In c r 0 +
        rowStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups := by
  unfold hSum cTotal bumpRow
  simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  by_cases hn : 1 < n
  · simp only [hn, true_and, ite_true]
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rcases Nat.lt_or_ge 1 (2 ^ D.k c) with hN | hN
      · rw [Nat.zero_add, Nat.mod_eq_of_lt hN, Finset.sum_range_one]
        simp
      · have hN1 : 2 ^ D.k c = 1 := by omega
        rw [hN1, Nat.zero_add, Nat.mod_self, Finset.sum_range_one]
        simp
    · rcases Nat.lt_or_ge (r + 1) (2 ^ D.k c) with h1 | h1
      · rw [Nat.mod_eq_of_lt h1, ite_eq_right (by omega : r ≠ 0),
          ite_eq_left (by omega : 0 < r + 1), ite_eq_left h0, Finset.sum_range_succ]
        ring
      · have hN : 2 ^ D.k c = r + 1 := by omega
        rw [hN, Nat.mod_self, ite_eq_right (by omega : r ≠ 0), ite_eq_left h0,
          Finset.sum_range_succ]
        simp
        ring
  · simp only [hn, false_and, ite_false, sub_zero]
    rcases Nat.lt_or_ge (r + 1) (2 ^ D.k c) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1, ite_eq_right (by omega), Finset.sum_range_succ]
      ring
    · have hN : 2 ^ D.k c = r + 1 := by omega
      rw [hN, Nat.mod_self, Nat.add_sub_cancel, ite_eq_left rfl, Finset.sum_range_succ]
      simp
      ring

end Sums

/-! ## One row -/

section Row

/-- `g ^ m` is `g ^ (m mod 2 ^ k)` for the generator of the trace domain. -/
theorem twoAdicGen_pow_mod {k : ℕ} (hk : k ≤ 32) (m : ℕ) :
    twoAdicGen k ^ m = twoAdicGen k ^ (m % 2 ^ k) := by
  have hg : IsPrimitiveRoot (twoAdicGen k) (2 ^ k) :=
    goldilocks_twoAdicGenerator_isPrimitiveRoot k hk
  conv_lhs => rw [← Nat.div_add_mod m (2 ^ k), pow_add, pow_mul, hg.pow_eq_one, one_pow, one_mul]

/-- **One row satisfies `RowOk`**, for every value `A` of the published sums, when the lookup
trace of the witness `wt` holds the coordinates of the honest running sums `hSum` (with the
values of the nodes read off the columns `t0`, which have the main columns of `wt`), the
published sum of the circuit is its entering sum plus its total, no message of a row vanishes and
the zeros vanish on the plain rows. -/
theorem rowOk_of_logup (D : NumData n w) (c : Fin n) (hk : D.k c ≤ 32)
    (hplain : (D.circ c).PlainOk)
    (hfix : ∀ j m, (D.fixed c j).eval
      (algebraMap GoldilocksField Fp3Model (twoAdicGen (D.k c) ^ m)) ∈ baseK)
    (hwid : lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize * 3 ≤
      (D.cl c).stage2.length)
    (t0 : Fin n → Fin w → GoldilocksField[X]) (wt : Wit n w P)
    (hmain : ∀ i ∈ (D.cl c).main, wt.1 c i = t0 c i) (β γ acc0 : Fp3Model)
    (hne : ∀ r < 2 ^ D.k c, ∀ l ∈ (D.circ c).graph.lookups,
      messageVal β γ (pBuf (P := P) D t0 c r) l ≠ 0)
    (hzero : ∀ r < 2 ^ D.k c, ∀ z ∈ (D.circ c).graph.zeros,
      (pBuf (P := P) D t0 c r).getD z 0 = 0)
    (hs2 : ∀ r < 2 ^ D.k c,
      ∀ grp < lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize,
      ∀ (kk : Fin 3) (i : Fin w), (D.cl c).stage2[grp * 3 + kk.val]? = some i →
        (wt.1 c i).eval (twoAdicGen (D.k c) ^ r) =
          fp3CoordEquiv (hSum (P := P) D t0 β γ (inAcc acc0 wt.2 c) c r grp) kk)
    (hA : accAt wt.2 c = inAcc acc0 wt.2 c + cTotal (P := P) D t0 β γ c)
    {r : ℕ} (hr : r < 2 ^ D.k c) (A : Fin P → Fp3Model) :
    RowOk (D.circ c) (D.k c) c.val n (D.cl c) (D.fixed c) β γ acc0 A wt.2
      (fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ r))
      (fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ (r + 1))) r := by
  unfold RowOk
  set G := lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize with hG
  set v := rowAt (D.circ c) (D.k c) (D.cl c) (D.fixed c) (numPublics β γ acc0 A c.val)
    (twoAdicGen (D.k c) ^ r) (fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ r))
    (fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ (r + 1))) with hv
  have hagree : RowAgree v (rowAt (P := P) (D.circ c) (D.k c) (D.cl c) (D.fixed c) #[]
      (twoAdicGen (D.k c) ^ r) (fun i => (t0 c i).eval (twoAdicGen (D.k c) ^ r))
      (fun i => (t0 c i).eval (twoAdicGen (D.k c) ^ (r + 1)))) :=
    rowAgree_rowAt _ _ _ _ _ _ _ fun i hi => by rw [hmain i hi]; exact ⟨rfl, rfl⟩
  obtain ⟨k₀, hnodes, hz, hlk⟩ := hplain
  have hb : ∀ i < k₀, (sweep ιK (D.circ c).graph.nodes v).getD i 0 =
      (pBuf (P := P) D t0 c r).getD i 0 :=
    fun i hi => getD_sweep_congr_of_plain ιK _ k₀ hnodes hagree hi
  refine ⟨fun z hz' => by rw [hb z (hz z hz')]; exact hzero r hr z hz', fun i => ?_⟩
  have hrow : RowB v := rowB_rowAt _ _ _ _ _ _ _ _ _ _ _ _ hfix
  have hvals : ∀ l ∈ (D.circ c).graph.lookups,
      (sweep ιK (D.circ c).graph.nodes v).getD l.multiplicity 0 =
        (pBuf (P := P) D t0 c r).getD l.multiplicity 0 ∧
      messageVal β γ (sweep ιK (D.circ c).graph.nodes v) l =
        messageVal β γ (pBuf (P := P) D t0 c r) l := by
    intro l hl
    refine ⟨hb _ (hlk l hl).1, ?_⟩
    unfold messageVal
    refine congrArg (β + ·) (Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    have hmem : l.args.getD i 0 ∈ l.args := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
      exact Array.getElem_mem hi'
    rw [hb _ ((hlk l hl).2 _ hmem)]
  -- The slots of a row hold the coordinates of the honest running sums.
  have hslot : ∀ grp < G, ∀ kk < 3, ∃ i, (D.cl c).stage2[grp * 3 + kk]? = some i := by
    intro grp hgrp kk hkk
    have hlt : grp * 3 + kk < (D.cl c).stage2.length := by omega
    exact ⟨_, List.getElem?_eq_getElem hlt⟩
  have hs2v : ∀ grp < G, ∑ k ∈ Finset.range 3, v.stage2.getD (grp * 3 + k) 0 * Fp3Model.basis k =
      hSum (P := P) D t0 β γ (inAcc acc0 wt.2 c) c r grp := by
    intro grp hgrp
    refine sum_coord3 _ _ fun kk hk => ?_
    obtain ⟨i, hi⟩ := hslot grp hgrp kk hk
    rw [hv, getD_rowAt_stage2 _ _ _ _ _ _ _ _ hi]
    exact congrArg _ (hs2 r hr grp hgrp ⟨kk, hk⟩ i hi)
  have hG0 : 0 < G := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_right _ _)
  have hnext : ∑ k ∈ Finset.range 3, v.stage2Next.getD k 0 * Fp3Model.basis k =
      hSum (P := P) D t0 β γ (inAcc acc0 wt.2 c) c ((r + 1) % 2 ^ D.k c) 0 := by
    refine sum_coord3 _ _ fun kk hkk => ?_
    obtain ⟨i, hi⟩ := hslot 0 hG0 kk hkk
    rw [Nat.zero_mul, Nat.zero_add] at hi
    rw [hv, getD_rowAt_stage2Next _ _ _ _ _ _ _ _ hi]
    refine congrArg _ ?_
    rw [← hs2 _ (Nat.mod_lt _ (Nat.two_pow_pos _)) 0 hG0 ⟨kk, hkk⟩ i
      (by rw [Nat.zero_mul, Nat.zero_add]; exact hi), ← twoAdicGen_pow_mod hk]
  have hbd : ∀ (q : Prop) [Decidable q], ∑ k ∈ Finset.range 3,
      (if q then bdry acc0 wt.2 c.val k else 0) * Fp3Model.basis k =
        if q then cTotal (P := P) D t0 β γ c else 0 := by
    intro q _
    split_ifs
    · unfold bdry
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [sum_coord3 _ (accAt wt.2 c) fun kk hk => coordsK_getD _ ⟨kk, hk⟩,
        sum_coord3 _ (inAcc acc0 wt.2 c) fun kk hk => coordsK_getD _ ⟨kk, hk⟩, hA]
      ring
    · simp
  have hwrap : ∑ k ∈ Finset.range 3,
      (honestWrap v n (2 ^ D.k c) r acc0 wt.2 c.val).getD k 0 * Fp3Model.basis k =
        hSum (P := P) D t0 β γ (inAcc acc0 wt.2 c) c r G := by
    have hsplit : ∀ k ∈ Finset.range 3,
        (honestWrap v n (2 ^ D.k c) r acc0 wt.2 c.val).getD k 0 * Fp3Model.basis k =
          (v.stage2Next.getD k 0 +
            if r = bumpRow n (2 ^ D.k c) then bdry acc0 wt.2 c.val k else 0) *
            Fp3Model.basis k := fun k hk => by
      rw [honestWrap, getD_ofFnK _ (Finset.mem_range.mp hk)]
    rw [Finset.sum_congr rfl hsplit]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hnext, hbd, hSum_wrap D t0 β γ _ c hr, hSum_groups]
  have hmem : ∀ i, (logupValues 3 tableK (D.circ c).graph.lookups
      (sweep ιK (D.circ c).graph.nodes v) v.stage2
      (honestWrap v n (2 ^ D.k c) r acc0 wt.2 c.val) v.publics #[] 0
      (D.circ c).lookupGroupSize).getD i 0 ∈ baseK := fun i =>
    logupValues_mem _ arrB_tableK (arrB_of_getD (sweep_mem _ hrow)) hrow.s2
      (arrB_ofFn fun j => add_mem (hrow.s2N.getD_mem _) (by
        split_ifs
        · rw [bdry, coordsK_getD, coordsK_getD]
          exact sub_mem (algebraMap_mem_baseK _) (algebraMap_mem_baseK _)
        · exact zero_mem _))
      hrow.pubs arrB_empty (zero_mem _) _ i
  exact logupValues_eq_zero_of_sums _ _ _ (pBuf (P := P) D t0 c r) _ _ _ β γ
    (hSum (P := P) D t0 β γ (inAcc acc0 wt.2 c) c r)
    (asm_publics_beta _ _ _ _ _ _ _ _ _ _ _ _) (asm_publics_gamma _ _ _ _ _ _ _ _ _ _ _ _)
    hvals (hne r hr) hs2v hwrap (fun grp _ => hSum_succ D t0 β γ _ c r grp) hmem i

end Row

/-! ## The honest witness -/

section Wit

/-- A message of a row outside the bad set does not vanish. -/
theorem messageVal_ne_zero_of_not_bad (D : NumData n w) (t : Fin n → Fin w → GoldilocksField[X])
    {β γ : Fp3Model} (hgood : ¬ LookupBad (lookupArgs (P := P) D t) β γ) (c : Fin n) {r : ℕ}
    (hr : r < 2 ^ D.k c) {l : Lookup} (hl : l ∈ (D.circ c).graph.lookups) :
    messageVal β γ (pBuf (P := P) D t c r) l ≠ 0 := by
  intro h0
  refine hgood ⟨l.args.toList.map fun a => (pBuf (P := P) D t c r).getD a 0, ?_, ?_⟩
  · simp only [lookupArgs, List.mem_flatMap, List.mem_map]
    exact ⟨c, List.mem_finRange c, r, List.mem_range.mpr hr, l, Array.mem_toList_iff.mpr hl, rfl⟩
  · refine Eq.trans ?_ h0
    rw [messageVal, List.length_map, Array.length_toList]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
      Array.getD_eq_getD_getElem? (xs := l.args),
      Array.getElem?_eq_getElem (Finset.mem_range.mp hi)]
    rfl

/-- **The honest lookup trace of a witness**: at every pair `(β, γ)` outside the bad set, the
lookup trace of every circuit holds on the rows the coordinates of the honest running sums
(`hSum`, with the node values of the columns at `(0, 0)` and the sum `inAcc` entering the
circuit, the first entering with `acc β γ`), and the published sum of every circuit is its
entering sum plus its total. The last circuit has no published sum (`accAt` is zero there), so
the sums of all the circuits balance against `acc β γ`. -/
def LogupHonestWit (D : NumData n w) (acc : Fp3Model → Fp3Model → Fp3Model)
    (wt : WitBG n w P) : Prop :=
  ∀ b g, ¬ LookupBad (lookupArgs (P := P) D (wt 0 0).1) b g →
    (∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c →
      ∀ grp < lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize,
      ∀ (kk : Fin 3) (i : Fin w), (D.cl c).stage2[grp * 3 + kk.val]? = some i →
        ((wt b g).1 c i).eval (twoAdicGen (D.k c) ^ r) =
          fp3CoordEquiv (hSum (P := P) D (wt 0 0).1 b g (inAcc (acc b g) (wt b g).2 c) c r grp)
            kk) ∧
    ∀ c : Fin n, accAt (wt b g).2 c =
      inAcc (acc b g) (wt b g).2 c + cTotal (P := P) D (wt 0 0).1 b g c

/-- **The honest witness, from the honest lookup trace**: a witness whose columns have degree
below the trace heights, whose main columns do not depend on `(β, γ)`, whose plain rows satisfy
the zeros of the graphs and whose lookup trace is honest is an honest witness, for circuits with
plain zeros and lookups, fixed columns with base values on the trace domain and room for one
extension element per lookup group. -/
theorem honestRowsWit_of_logup (D : NumData n w) (acc : Fp3Model → Fp3Model → Fp3Model)
    (wt : WitBG n w P) (htdeg : ∀ b g c i, ((wt b g).1 c i).natDegree < 2 ^ D.k c)
    (hmain : MainFixed D.cl wt) (hk : ∀ c, D.k c ≤ 32) (hplain : ∀ c, (D.circ c).PlainOk)
    (hfix : ∀ c j m, ∃ y : GoldilocksField, (D.fixed c j).eval
      (algebraMap GoldilocksField Fp3Model (twoAdicGen (D.k c) ^ m)) =
        algebraMap GoldilocksField Fp3Model y)
    (hwid : ∀ c, lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize * 3 ≤
      (D.cl c).stage2.length)
    (hzero : ∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ z ∈ (D.circ c).graph.zeros,
      (pBuf (P := P) D (wt 0 0).1 c r).getD z 0 = 0)
    (hlog : LogupHonestWit D acc wt) : HonestRowsWit D acc wt := by
  refine ⟨htdeg, hmain, fun b g hgood c r hr A => ?_⟩
  obtain ⟨hs2, hA⟩ := hlog b g hgood
  exact rowOk_of_logup D c (hk c) (hplain c)
    (fun j m => by obtain ⟨y, hy⟩ := hfix c j m; rw [hy]; exact algebraMap_mem_baseK y)
    (hwid c) (wt 0 0).1 (wt b g) (fun i hi => hmain b g c i hi) b g (acc b g)
    (fun _ hr' _ hl => messageVal_ne_zero_of_not_bad D _ hgood c hr' hl) (hzero c) (hs2 c)
    (hA c) hr A

/-- **`wholeRel` for a witness with the honest lookup trace**, with the concrete numerators and
record map and `εL = (∑ c, 2 ^ k c · #lookups c) / p ^ 3`. -/
theorem wholeRel_of_logup {kOpen mw mo nR : ℕ} (sh : HShape n R) (hok : sh.Ok)
    (D : NumData n w) (hk : ∀ c, D.k c = sh.logN (sh.lay c)) (hP : ∀ p : Fin P, p.val + 1 < n)
    (hS : 1 ≤ S) (Num₀ : NumFam n w P) (pk : ProvingKey)
    (claimsOf : WitBG n w P → ByteZk.Claims) (s : KStmt) (wt : WitBG n w P)
    (hcl : claimsOf wt = s.1) (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) s.2)
    (htdeg : ∀ b g c i, ((wt b g).1 c i).natDegree < 2 ^ D.k c)
    (hmain : MainFixed D.cl wt) (hplain : ∀ c, (D.circ c).PlainOk)
    (hfix : ∀ c j m, ∃ y : GoldilocksField, (D.fixed c j).eval
      (algebraMap GoldilocksField Fp3Model (twoAdicGen (D.k c) ^ m)) =
        algebraMap GoldilocksField Fp3Model y)
    (hwid : ∀ c, lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize * 3 ≤
      (D.cl c).stage2.length)
    (hzero : ∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ z ∈ (D.circ c).graph.zeros,
      (pBuf (P := P) D (wt 0 0).1 c r).getD z 0 = 0)
    (hlog : LogupHonestWit D (accBG s.1) wt)
    (hdeg : ∀ b g α, NumDegOk (sh.circuit (S := S) (numAtOf (P := P) D b g α (accBG s.1 b g)))) :
    wholeRel (sh.circuit (S := S) Num₀) (numOfRec (numAtOf D)) claimsOf pk
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk)
      ((∑ c, 2 ^ D.k c * (D.circ c).graph.lookups.size : ℕ) / (Goldilocks.order : ℝ) ^ 3)
      s wt :=
  wholeRel_of_honest sh hok D hk hP hS Num₀ pk claimsOf s wt hcl hcov
    (honestRowsWit_of_logup D _ wt htdeg hmain
      (fun c => by rw [hk c]; exact (hok _).2) hplain hfix hwid hzero hlog) hdeg

end Wit

/-! ## The constructed witness -/

section Construct

/-- The interpolant of the values `vals` on the trace domain of `2 ^ k` rows. -/
noncomputable def domInterp (k : ℕ) (vals : ℕ → GoldilocksField) : GoldilocksField[X] :=
  Lagrange.interpolate (Finset.range (2 ^ k)) (fun r => twoAdicGen k ^ r) vals

theorem injOn_twoAdicGen_pow {k : ℕ} (hk : k ≤ 32) :
    Set.InjOn (fun r => twoAdicGen k ^ r) (Finset.range (2 ^ k) : Set ℕ) := fun _ ha _ hb h =>
  (goldilocks_twoAdicGenerator_isPrimitiveRoot k hk).pow_inj (Finset.mem_range.mp ha)
    (Finset.mem_range.mp hb) h

theorem eval_domInterp {k : ℕ} (hk : k ≤ 32) (vals : ℕ → GoldilocksField) {r : ℕ}
    (hr : r < 2 ^ k) : (domInterp k vals).eval (twoAdicGen k ^ r) = vals r :=
  Lagrange.eval_interpolate_at_node vals (injOn_twoAdicGen_pow hk) (Finset.mem_range.mpr hr)

theorem natDegree_domInterp_lt {k : ℕ} (hk : k ≤ 32) (vals : ℕ → GoldilocksField) :
    (domInterp k vals).natDegree < 2 ^ k := by
  by_cases h0 : domInterp k vals = 0
  · rw [h0, natDegree_zero]
    exact Nat.two_pow_pos _
  · rw [natDegree_lt_iff_degree_lt h0]
    have := Lagrange.degree_interpolate_lt vals (injOn_twoAdicGen_pow hk)
    rwa [Finset.card_range] at this

variable (D : NumData n w)

/-- Columns with the same main values give the same values of the plain nodes. -/
theorem pBuf_congr {c : Fin n} {k₀ : ℕ}
    (hnodes : ∀ i < k₀, ∀ node, (D.circ c).graph.nodes[i]? = some node → node.Plain)
    {t t' : Fin n → Fin w → GoldilocksField[X]} (ht : ∀ i ∈ (D.cl c).main, t c i = t' c i)
    (r : ℕ) {j : ℕ} (hj : j < k₀) :
    (pBuf (P := P) D t c r).getD j 0 = (pBuf (P := P) D t' c r).getD j 0 :=
  getD_sweep_congr_of_plain ιK _ k₀ hnodes
    (rowAgree_rowAt _ _ _ _ _ _ _ fun i hi => by rw [ht i hi]; exact ⟨rfl, rfl⟩) hj

section Congr

variable {D} {c : Fin n} (hplain : (D.circ c).PlainOk) {t t' : Fin n → Fin w → GoldilocksField[X]}
  (ht : ∀ i ∈ (D.cl c).main, t c i = t' c i)
include hplain ht

/-- The multiplicity and the message of a lookup only read the main columns. -/
theorem lookup_congr (r : ℕ) (β γ : Fp3Model) {l : Lookup} (hl : l ∈ (D.circ c).graph.lookups) :
    (pBuf (P := P) D t c r).getD l.multiplicity 0 = (pBuf (P := P) D t' c r).getD l.multiplicity 0
      ∧ messageVal β γ (pBuf (P := P) D t c r) l = messageVal β γ (pBuf (P := P) D t' c r) l := by
  obtain ⟨k₀, hnodes, -, hlk⟩ := hplain
  refine ⟨pBuf_congr D hnodes ht r (hlk l hl).1, ?_⟩
  unfold messageVal
  refine congrArg (β + ·) (Finset.sum_congr rfl fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hmem : l.args.getD i 0 ∈ l.args := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
    exact Array.getElem_mem hi'
  rw [pBuf_congr D hnodes ht r ((hlk l hl).2 _ hmem)]

theorem rowStep_congr (r : ℕ) (β γ : Fp3Model) :
    rowStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups =
      rowStep β γ (pBuf (P := P) D t' c r) (D.circ c).graph.lookups := by
  unfold rowStep
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ :=
    lookup_congr hplain ht r β γ (getD_mem_lookups (Finset.mem_range.mp hj))
  rw [h1, h2]

theorem groupStep_congr (r : ℕ) (β γ : Fp3Model) (gs grp : ℕ) :
    groupStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups gs grp =
      groupStep β γ (pBuf (P := P) D t' c r) (D.circ c).graph.lookups gs grp := by
  unfold groupStep
  refine Finset.sum_congr rfl fun j hj => ?_
  have hlt : grp * max gs 1 + j < (D.circ c).graph.lookups.size := by
    have h := Finset.mem_range.mp hj
    generalize (grp + 1) * max gs 1 = _a at h
    generalize grp * max gs 1 = _b at h ⊢
    omega
  obtain ⟨h1, h2⟩ := lookup_congr hplain ht r β γ (getD_mem_lookups hlt)
  rw [h1, h2]

theorem cTotal_congr (β γ : Fp3Model) :
    cTotal (P := P) D t β γ c = cTotal (P := P) D t' β γ c := by
  unfold cTotal
  exact Finset.sum_congr rfl fun r _ => rowStep_congr hplain ht r β γ

theorem hSum_congr (β γ In : Fp3Model) (r grp : ℕ) :
    hSum (P := P) D t β γ In c r grp = hSum (P := P) D t' β γ In c r grp := by
  unfold hSum
  rw [cTotal_congr hplain ht, Finset.sum_congr rfl fun r' _ => rowStep_congr hplain ht r' β γ,
    Finset.sum_congr rfl fun g' _ => groupStep_congr hplain ht r β γ _ g']

end Congr


/-- The total of circuit `c`, zero past the circuits. -/
noncomputable def totAt (t : Fin n → Fin w → GoldilocksField[X]) (β γ : Fp3Model) (c : ℕ) :
    Fp3Model :=
  if h : c < n then cTotal (P := P) D t β γ ⟨c, h⟩ else 0

/-- **The honest published sums**: sum `p` is the entering sum `acc0` plus the totals of the
circuits `0, …, p`. -/
noncomputable def honestAccs (t : Fin n → Fin w → GoldilocksField[X]) (acc0 β γ : Fp3Model) :
    Fin P → Fp3Model :=
  fun p => acc0 + ∑ c ∈ Finset.range (p.val + 1), totAt (P := P) D t β γ c

/-- **The published sums chain the totals** when every circuit but the last publishes its sum
(`P + 1 = n`) and the sums of all the circuits balance against `acc0`. -/
theorem accAt_honestAccs (t : Fin n → Fin w → GoldilocksField[X]) (acc0 β γ : Fp3Model)
    (hPn : P + 1 = n) (hbal : acc0 + ∑ c ∈ Finset.range n, totAt (P := P) D t β γ c = 0)
    (c : Fin n) :
    accAt (honestAccs (P := P) D t acc0 β γ) c =
      inAcc acc0 (honestAccs (P := P) D t acc0 β γ) c + cTotal (P := P) D t β γ c := by
  have htot : cTotal (P := P) D t β γ c = totAt (P := P) D t β γ c.val := by
    rw [totAt, dite_eq_left c.isLt]
  have hacc : ∀ p (hp : p < P), accAt (honestAccs (P := P) D t acc0 β γ) p =
      acc0 + ∑ c ∈ Finset.range (p + 1), totAt (P := P) D t β γ c := fun p hp => by
    rw [accAt, dite_eq_left hp]
    rfl
  rw [htot]
  rcases Nat.lt_or_ge c.val P with hc | hc
  · rw [hacc _ hc, inAcc]
    split_ifs with h0
    · rw [h0, Nat.zero_add, Finset.sum_range_one]
    · rw [hacc _ (by omega), Nat.sub_add_cancel (by omega), Finset.sum_range_succ]
      ring
  · have hn : Finset.range n = Finset.range (c.val + 1) := congrArg Finset.range (by omega)
    rw [hn, Finset.sum_range_succ] at hbal
    rw [accAt, dite_eq_right (by omega), inAcc]
    split_ifs with h0
    · rw [h0] at hbal ⊢
      rw [Finset.range_zero, Finset.sum_empty, zero_add] at hbal
      exact hbal.symm
    · rw [hacc _ (by omega), Nat.sub_add_cancel (by omega), ← hbal]
      ring

/-- **The honest columns**: the main columns are `t0`; the column at slot `j` of the lookup trace
of circuit `c` interpolates coordinate `j mod 3` of the honest running sum entering group `j / 3`,
the first circuit entering with `acc0` and the others with the honest published sums. -/
noncomputable def logupCols (t0 : Fin n → Fin w → GoldilocksField[X]) (acc0 β γ : Fp3Model) :
    Fin n → Fin w → GoldilocksField[X] := fun c i =>
  if i ∈ (D.cl c).main then t0 c i
  else domInterp (D.k c) fun r => fp3CoordEquiv
    (hSum (P := P) D t0 β γ (inAcc acc0 (honestAccs (P := P) D t0 acc0 β γ) c) c r
      ((D.cl c).stage2.idxOf i / 3)) ⟨(D.cl c).stage2.idxOf i % 3, Nat.mod_lt _ (by norm_num)⟩

/-- **The honest witness** of the main columns `t0`, at `(β, γ)`: the honest columns and the
honest published sums, the first circuit entering with `acc β γ`. -/
noncomputable def logupWit (t0 : Fin n → Fin w → GoldilocksField[X])
    (acc : Fp3Model → Fp3Model → Fp3Model) : WitBG n w P :=
  fun b g => (logupCols (P := P) D t0 (acc b g) b g, honestAccs (P := P) D t0 (acc b g) b g)

theorem logupWit_main (t0 : Fin n → Fin w → GoldilocksField[X])
    (acc : Fp3Model → Fp3Model → Fp3Model) (b g : Fp3Model) (c : Fin n) {i : Fin w}
    (hi : i ∈ (D.cl c).main) : (logupWit (P := P) D t0 acc b g).1 c i = t0 c i :=
  ite_eq_left hi

/-- **The constructed witness is honest.** From main columns `t0` of degree below the trace
heights whose plain rows satisfy the zeros of the graphs, at circuits with plain zeros and
lookups, fixed columns with base values on the trace domain, a lookup trace of distinct columns
outside the main columns with room for one extension element per group, one published sum per
circuit but the last, and sums of all the circuits that balance against `acc β γ` wherever no
message vanishes. -/
theorem honestRowsWit_logupWit (t0 : Fin n → Fin w → GoldilocksField[X])
    (acc : Fp3Model → Fp3Model → Fp3Model) (htdeg : ∀ c i, (t0 c i).natDegree < 2 ^ D.k c)
    (hk : ∀ c, D.k c ≤ 32) (hplain : ∀ c, (D.circ c).PlainOk)
    (hfix : ∀ c j m, ∃ y : GoldilocksField, (D.fixed c j).eval
      (algebraMap GoldilocksField Fp3Model (twoAdicGen (D.k c) ^ m)) =
        algebraMap GoldilocksField Fp3Model y)
    (hwid : ∀ c, lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize * 3 ≤
      (D.cl c).stage2.length)
    (hnodup : ∀ c, (D.cl c).stage2.Nodup) (hdisj : ∀ c, ∀ i ∈ (D.cl c).stage2, i ∉ (D.cl c).main)
    (hPn : P + 1 = n)
    (hzero : ∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ z ∈ (D.circ c).graph.zeros,
      (pBuf (P := P) D t0 c r).getD z 0 = 0)
    (hbal : ∀ b g, (∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ l ∈ (D.circ c).graph.lookups,
        messageVal b g (pBuf (P := P) D t0 c r) l ≠ 0) →
      acc b g + ∑ c ∈ Finset.range n, totAt (P := P) D t0 b g c = 0) :
    HonestRowsWit D acc (logupWit (P := P) D t0 acc) := by
  have hm := logupWit_main (P := P) D t0 acc
  refine honestRowsWit_of_logup D acc _ (fun b g c i => ?_)
    (fun b g c i hi => by rw [hm b g c hi, hm 0 0 c hi]) hk hplain hfix hwid
    (fun c r hr z hz => ?_) fun b g hgood => ?_
  · show (logupCols (P := P) D t0 (acc b g) b g c i).natDegree < _
    unfold logupCols
    split_ifs
    · exact htdeg c i
    · exact natDegree_domInterp_lt (hk c) _
  · obtain ⟨k₀, hnodes, hzk, -⟩ := hplain c
    rw [pBuf_congr D hnodes (fun i hi => hm 0 0 c hi) r (hzk z hz)]
    exact hzero c r hr z hz
  · have hne : ∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ l ∈ (D.circ c).graph.lookups,
        messageVal b g (pBuf (P := P) D t0 c r) l ≠ 0 := fun c r hr l hl => by
      rw [← (lookup_congr (hplain c) (fun i hi => hm 0 0 c hi) r b g hl).2]
      exact messageVal_ne_zero_of_not_bad D _ hgood c hr hl
    refine ⟨fun c r hr grp hgrp kk i hi => ?_, fun c => ?_⟩
    · obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
      have hnm : i ∉ (D.cl c).main := hdisj c i (hget ▸ List.getElem_mem hlt)
      have hidx : (D.cl c).stage2.idxOf i = grp * 3 + kk.val := by
        rw [← hget]
        exact (hnodup c).idxOf_getElem _ hlt
      show (logupCols (P := P) D t0 (acc b g) b g c i).eval _ = _
      rw [logupCols, ite_eq_right hnm, eval_domInterp (hk c) _ hr,
        hSum_congr (hplain c) (fun i hi => hm 0 0 c hi)]
      have h1 : (grp * 3 + kk.val) / 3 = grp := by omega
      have h2 : ∀ h : (grp * 3 + kk.val) % 3 < 3, (⟨(grp * 3 + kk.val) % 3, h⟩ : Fin 3) = kk :=
        fun h => Fin.ext (by show (grp * 3 + kk.val) % 3 = kk.val; omega)
      simp only [hidx, h1, h2]
      rfl
    · show accAt (honestAccs (P := P) D t0 (acc b g) b g) c =
        inAcc (acc b g) (honestAccs (P := P) D t0 (acc b g) b g) c + _
      rw [cTotal_congr (hplain c) (fun i hi => hm 0 0 c hi)]
      exact accAt_honestAccs D t0 (acc b g) b g hPn (hbal b g hne) c

/-- **`wholeRel` for the constructed honest witness.** -/
theorem wholeRel_of_logupWit {kOpen mw mo nR : ℕ} (sh : HShape n R) (hok : sh.Ok)
    (hk : ∀ c, D.k c = sh.logN (sh.lay c)) (hS : 1 ≤ S) (Num₀ : NumFam n w P) (pk : ProvingKey)
    (claimsOf : WitBG n w P → ByteZk.Claims) (s : KStmt) (t0 : Fin n → Fin w → GoldilocksField[X])
    (hcl : claimsOf (logupWit (P := P) D t0 (accBG s.1)) = s.1)
    (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) s.2)
    (htdeg : ∀ c i, (t0 c i).natDegree < 2 ^ D.k c) (hplain : ∀ c, (D.circ c).PlainOk)
    (hfix : ∀ c j m, ∃ y : GoldilocksField, (D.fixed c j).eval
      (algebraMap GoldilocksField Fp3Model (twoAdicGen (D.k c) ^ m)) =
        algebraMap GoldilocksField Fp3Model y)
    (hwid : ∀ c, lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize * 3 ≤
      (D.cl c).stage2.length)
    (hnodup : ∀ c, (D.cl c).stage2.Nodup) (hdisj : ∀ c, ∀ i ∈ (D.cl c).stage2, i ∉ (D.cl c).main)
    (hPn : P + 1 = n)
    (hzero : ∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ z ∈ (D.circ c).graph.zeros,
      (pBuf (P := P) D t0 c r).getD z 0 = 0)
    (hbal : ∀ b g, (∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ l ∈ (D.circ c).graph.lookups,
        messageVal b g (pBuf (P := P) D t0 c r) l ≠ 0) →
      accBG s.1 b g + ∑ c ∈ Finset.range n, totAt (P := P) D t0 b g c = 0)
    (hdeg : ∀ b g α, NumDegOk (sh.circuit (S := S) (numAtOf (P := P) D b g α (accBG s.1 b g)))) :
    wholeRel (sh.circuit (S := S) Num₀) (numOfRec (numAtOf D)) claimsOf pk
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk)
      ((∑ c, 2 ^ D.k c * (D.circ c).graph.lookups.size : ℕ) / (Goldilocks.order : ℝ) ^ 3)
      s (logupWit (P := P) D t0 (accBG s.1)) :=
  wholeRel_of_honest sh hok D hk (fun p => by have := p.isLt; omega) hS Num₀ pk claimsOf s _
    hcl hcov
    (honestRowsWit_logupWit D t0 _ htdeg (fun c => by rw [hk c]; exact (hok _).2) hplain hfix
      hwid hnodup hdisj hPn hzero hbal) hdeg

end Construct

end Cryptix.CertiFRI.Zk.WholeProof
