import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonestDeg
import CryptixProofs.CertiFRI.Theory.Stark.LogupDegreeTight

/-!
# The numerators fit the quotient, constraint by constraint

`natDegree_numPolyM_numOf_le` bounds a numerator by `(max groupSize 1 + 1)` times the largest
degree of any node, column or boundary term. Here each constraint gets its own bound
(`numBoundDeg`), from the degree bounds `sweepDeg` of the nodes (columns `dcol`, first-row and
last-row selectors `dsel`, transition selector `1`):

* a zero has the degree of its node, at most `rootDeg`;
* a lookup group of at most `G = min (max groupSize 1) lookups.size` messages has degree at most
  `G · argDeg + max Dd multDeg` (`natDegree_logupValues_le_tight`), where `argDeg` and `multDeg`
  bound the argument and multiplicity nodes and `Dd = max dcol (dsel + dm)` the accumulator
  difference, a lookup column or the next row plus a selector times the boundary term, whose
  masks have degree at most `dm`.

With blinded columns (`dcol = 2 N - 1`), `dsel = N - 1` and masks of the mask layer
(`dm = 2 N_lm - 1`), `numDegOk_of_tight` gives `NumDegOk` when `numBoundDeg < (S + 1) · N` for
every circuit. On the three hiding fixtures this holds at `S = 8`, the largest `zkSlices`, and
at each circuit's own `zkSlices` (`CryptixTest/CertiFRI/Stark/V6ZkSlicesFit.lean` evaluates the same
bound), where the bound of `numDegOk_of_bound` needs `S = 11`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Zk.HidingHeights
open Polynomial

variable {n w S P R : ℕ}

/-! ## The bound -/

section Bound

variable {F : Type}

/-- The largest degree bound of a zero of the circuit. -/
def rootDeg (dcol dsel : ℕ) (c : Circuit F) : ℕ :=
  (c.graph.zeros.toList.map fun z => (sweepDeg dcol dsel c.graph.nodes).getD z 0).foldl max 0

/-- The largest degree bound of an argument node of a lookup. -/
def argDeg (dcol dsel : ℕ) (c : Circuit F) : ℕ :=
  (c.graph.lookups.toList.map fun l =>
    (l.args.toList.map fun a => (sweepDeg dcol dsel c.graph.nodes).getD a 0).foldl max 0).foldl
    max 0

/-- The largest degree bound of a multiplicity node of a lookup. -/
def multDeg (dcol dsel : ℕ) (c : Circuit F) : ℕ :=
  (c.graph.lookups.toList.map fun l =>
    (sweepDeg dcol dsel c.graph.nodes).getD l.multiplicity 0).foldl max 0

/-- **The degree bound of a numerator**, constraint by constraint. -/
def numBoundDeg (dcol dsel dm : ℕ) (c : Circuit F) : ℕ :=
  max (rootDeg dcol dsel c)
    (min (max c.lookupGroupSize 1) c.graph.lookups.size * argDeg dcol dsel c +
      max (max dcol (dsel + dm)) (multDeg dcol dsel c))

theorem le_foldl_max_of_mem {l : List ℕ} {x : ℕ} (init : ℕ) (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · clear ih
      suffices h : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a from
        (le_max_right init x).trans (h l _)
      intro l
      induction l with
      | nil => exact fun a => le_rfl
      | cons z l ih => exact fun a => (le_max_left a z).trans (ih _)
    · exact ih _ hx

theorem le_rootDeg (dcol dsel : ℕ) (c : Circuit F) {i : ℕ} (hi : i < c.graph.zeros.size) :
    (sweepDeg dcol dsel c.graph.nodes).getD (c.graph.zeros.getD i 0) 0 ≤ rootDeg dcol dsel c := by
  refine le_foldl_max_of_mem 0 (List.mem_map.mpr ⟨_, ?_, rfl⟩)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  exact Array.getElem_mem_toList hi

theorem le_argDeg (dcol dsel : ℕ) (c : Circuit F) {l : Lookup} (hl : l ∈ c.graph.lookups)
    {a : ℕ} (ha : a ∈ l.args) :
    (sweepDeg dcol dsel c.graph.nodes).getD a 0 ≤ argDeg dcol dsel c := by
  have h1 : (sweepDeg dcol dsel c.graph.nodes).getD a 0 ≤
      (l.args.toList.map fun a => (sweepDeg dcol dsel c.graph.nodes).getD a 0).foldl max 0 :=
    le_foldl_max_of_mem 0 (List.mem_map.mpr ⟨a, Array.mem_toList_iff.mpr ha, rfl⟩)
  exact h1.trans (le_foldl_max_of_mem 0
    (List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩))

theorem le_multDeg (dcol dsel : ℕ) (c : Circuit F) {l : Lookup} (hl : l ∈ c.graph.lookups) :
    (sweepDeg dcol dsel c.graph.nodes).getD l.multiplicity 0 ≤ multDeg dcol dsel c :=
  le_foldl_max_of_mem 0 (List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩)

end Bound

/-! ## The degree of a substituted numerator -/

section Subst

variable (g : GoldilocksField) (f : Fin w → GoldilocksField[X])
  (U : Fin P × Fin 3 → GoldilocksField[X])

/-- **The degree of a substituted numerator**, constraint by constraint. -/
theorem natDegree_numPolyM_numOf_le_tight (circ : Circuit Goldilocks) (k pos n : ℕ)
    (cl : ColLayout w) (fixed : ℕ → Fp3Model[X]) (β γ α acc0 : Fp3Model)
    (A : Fin P → Fp3Model) {dcol dm : ℕ} (hf : ∀ i, (f i).natDegree ≤ dcol)
    (hfix : ∀ j, (fixed j).natDegree ≤ dcol) (hU : ∀ l, (U l).natDegree ≤ dm) :
    (HidingMulti.numPolyM g (numOf circ k pos n cl fixed β γ α acc0 A) f U).natDegree ≤
      numBoundDeg dcol (2 ^ k - 1) dm circ := by
  rw [numPolyM_eq_subst, numOf_eq_fold, map_foldAlpha, subst_kC]
  refine natDegree_foldAlpha_C_le _ _ fun i => ?_
  rw [map_constraintValsSel]
  have hrow := rowDegLE_subst g f U circ k cl fixed β γ acc0 A pos hf hfix
  have hι : ∀ a, (subst g f U (numConst (w := w) (P := P) a)).natDegree = 0 := fun a => by
    rw [numConst, subst_kC, natDegree_C]
  have hbuf := natDegree_sweep_le _ hι circ.graph.nodes hrow
  by_cases hi : i < circ.graph.zeros.size
  · rw [getD_constraintValsSel_zero _ _ _ _ _ _ _ hi]
    exact ((hbuf _).trans (le_rootDeg _ _ circ hi)).trans (le_max_left _ _)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    rw [getD_constraintValsSel_logup]
    have hsel : (subst g f U (if decide (1 < n) then
        (numRow circ (algebraMap GoldilocksField Fp3Model (twoAdicGen k)) (2 ^ k) cl fixed
          (numPublics β γ acc0 A pos)).isFirstRow
      else (numRow circ (algebraMap GoldilocksField Fp3Model (twoAdicGen k)) (2 ^ k) cl fixed
          (numPublics β γ acc0 A pos)).isLastRow)).natDegree ≤ 2 ^ k - 1 := by
      split
      · exact hrow.isFirstRow
      · exact hrow.isLastRow
    refine (natDegree_logupValues_le_tight 3 _ _ _ _ _ _ _ _ _ (argDeg dcol (2 ^ k - 1) circ)
      (multDeg dcol (2 ^ k - 1) circ) (max dcol (2 ^ k - 1 + dm)) (2 ^ k - 1) dm
      (fun m => ?_) hrow.publics
      (fun l hl a ha => (hbuf a).trans (le_argDeg _ _ circ hl ha))
      (fun l hl => (hbuf _).trans (le_multDeg _ _ circ hl))
      (fun m => (hrow.stage2 m).trans (le_max_left _ _))
      (fun m => (hrow.stage2Next m).trans (le_max_left _ _))
      (natDegree_subst_numDelta_le g f U hU _ k pos n _ β γ acc0 A) hsel
      (le_max_right _ _) j).trans (le_max_right _ _)
    exact Nat.le_zero.mp (natDegree_getD_le (fun x hx => by
      simp only [numTable, Array.map_map, Array.mem_map, Function.comp_apply, subst_kC] at hx
      obtain ⟨e, -, rfl⟩ := hx
      exact (natDegree_C _).le) m)

end Subst

/-! ## `NumDegOk` from the key -/

/-- **The numerators fit the quotient** when, for every circuit of log height `k`, the bound
`numBoundDeg` with blinded columns (`2 · 2 ^ k - 1`), selectors of degree `2 ^ k - 1` and masks
of the mask layer is below `(S + 1) · 2 ^ k`, and the fixed columns have degree below twice the
trace height. -/
theorem numDegOk_of_tight (sh : HShape n R) (D : NumData n w)
    (hk : ∀ c, D.k c = sh.logN (sh.lay c))
    (hfix : ∀ c j, (D.fixed c j).natDegree ≤ 2 * 2 ^ D.k c - 1)
    (hb : ∀ c, numBoundDeg (2 * 2 ^ D.k c - 1) (2 ^ D.k c - 1) (2 * 2 ^ sh.logN sh.lm - 1)
      (D.circ c) < (S + 1) * 2 ^ D.k c)
    (β γ α acc0 : Fp3Model) :
    NumDegOk (sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)) := by
  intro c A f U hf hU
  have hN : (sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)).N
      ((sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)).lay c) = 2 ^ D.k c := by
    rw [hk c]; rfl
  rw [hN] at hf ⊢
  have hlm : (sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)).N
      (sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)).lm = 2 ^ sh.logN sh.lm := rfl
  rw [hlm] at hU
  have hg : (sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)).g
      ((sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)).lay c) = twoAdicGen (D.k c) := by
    rw [hk c]; rfl
  rw [hg]
  exact (natDegree_numPolyM_numOf_le_tight _ _ _ (D.circ c) (D.k c) c.val n (D.cl c)
    (D.fixed c) β γ α acc0 A (fun i => Nat.le_sub_one_of_lt (hf i)) (hfix c)
    (fun l => Nat.le_sub_one_of_lt (hU l))).trans_lt (hb c)

end Cryptix.CertiFRI.Zk.WholeProof
