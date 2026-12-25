import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonest

/-!
# A satisfiable instance of the honest witness and of `wholeRel`

One circuit of log height `k` (`2 ≤ k ≤ 32`) with an empty constraint graph: no zeros and no
lookups, one main column and no lookup column, no published sum (`P = 0`). Its lookup constraint
is still present: the single group of no lookups constrains the lookup sum to step by the
boundary term only, which for one circuit is the leaving sum `0` less the entering sum `acc0`
on the last row. The zero witness is honest when the entering sum is zero, as it is with no
claims.

* `rowOk_triv`, `honestRowsWit_triv`: the zero witness is an honest witness, for the entering
  sum `0`.
* `numOf_triv_eq_zero`, `numDegOk_triv`: with the entering sum `0` the numerator is zero, so it
  fits the quotient for every `S`.
* `hHonest_triv`: `HHonest` for the circuit of every record with entering sum `0`.
* `wholeRel_triv`: **`wholeRel` holds with `εL = 0`** for the zero witness and a statement with no
  claims, for every key and every table covering the fixed tree.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingProver
open Polynomial

/-! ## Lookup constraints with no lookups -/

section NoLookups

theorem lookupGroups_zero (gs : ℕ) : lookupGroups 0 gs = 1 := by
  unfold lookupGroups
  rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  rfl

/-- With no lookups the lookup constraints are the `d` coordinates of
`stage2Next + sel · δ - stage2`: they vanish when these do. -/
theorem getD_logupValues_nil {R : Type} [CommRing R] (d : ℕ) (T : Array R)
    (buf st stn pubs δ : Array R) (sel : R) (gs : ℕ)
    (h : ∀ k < d, stn.getD k 0 + sel * δ.getD k 0 - st.getD k 0 = 0) (i : ℕ) :
    (Model.logupValues d T #[] buf st stn pubs δ sel gs).getD i 0 = 0 := by
  by_cases hi : i < d
  · have := getD_logupValues d T #[] buf st stn pubs δ sel gs (g := 0) (k := i)
      (by rw [Array.size_empty, lookupGroups_zero]; omega) hi
    rw [Nat.zero_mul, Nat.zero_add] at this
    rw [this]
    simp [Model.groupConstraint, Model.coordMul, Model.sumRange_eq, lookupGroups_zero]
    have h' : ∀ k < d, stn[k]?.getD 0 + sel * δ[k]?.getD 0 - st[k]?.getD 0 = 0 := fun k hk => by
      simpa only [Array.getD_eq_getD_getElem?] using h k hk
    have hO : ∀ (c : Prop) [Decidable c] (a : R), (if c then some a else none).getD 0 =
        if c then a else 0 := by
      intro c _ a
      split <;> rfl
    simp (config := { contextual := true }) [Array.getElem?_ofFn, h', hO]
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none]
    · rfl
    · rw [size_logupValues, Array.size_empty, lookupGroups_zero]; omega

end NoLookups

/-! ## The instance -/

section Instance

/-- The column layout: one main column, no lookup column. -/
def trivLayout : ColLayout 1 := ⟨[0], []⟩

/-- One circuit of log height `k` with an empty constraint graph. -/
noncomputable def trivData (k : ℕ) : NumData 1 1 where
  circ _ := default
  k _ := k
  cl _ := trivLayout
  fixed _ _ := 0

/-- One layer of log height `k`, holding the circuit and the masks. -/
def trivShape (k : ℕ) : HShape 1 0 := ⟨fun _ => k, fun _ => 0, 0⟩

/-- The zero witness: zero columns and no published sum. -/
noncomputable def trivWit : WitBG 1 1 0 := fun _ _ => (fun _ _ => 0, Fin.elim0)

theorem trivShape_ok {k : ℕ} (hk : 2 ≤ k ∧ k ≤ 32) : (trivShape k).Ok := fun _ => hk

/-- The empty graph has no zeros and no lookups. -/
theorem default_zeros : (default : Circuit Goldilocks).graph.zeros = #[] := rfl

theorem default_lookups : (default : Circuit Goldilocks).graph.lookups = #[] := rfl

/-- **Every row of the empty circuit satisfies `RowOk`** for the entering sum `0`. -/
theorem rowOk_triv (k : ℕ) (β γ : Fp3Model) (A A₀ : Fin 0 → Fp3Model)
    (cur nxt : Fin 1 → GoldilocksField) (r : ℕ) :
    RowOk (default : Circuit Goldilocks) k 0 1 trivLayout (fun _ => 0) β γ 0 A A₀ cur nxt r := by
  refine ⟨fun z hz => by rw [default_zeros] at hz; simp at hz, fun i => ?_⟩
  rw [default_lookups]
  refine getD_logupValues_nil _ _ _ _ _ _ _ _ _ (fun j hj => ?_) i
  simp [honestWrap, bdry, inAcc, accAt, rowAt, numRow, mapRow, trivLayout,
    Array.getD_eq_getD_getElem?, hj, coordsK]

/-- Every row of the zero witness satisfies `RowOk`. -/
theorem rowsOk_triv (k : ℕ) (b g : Fp3Model) :
    RowsOk (P := 0) (trivData k) b g 0 (trivWit b g) := by
  intro c r _ A
  obtain rfl : c = 0 := Subsingleton.elim _ _
  exact rowOk_triv k b g A _ _ _ r

/-- **The zero witness is honest**, for the entering sum `0`. -/
theorem honestRowsWit_triv (k : ℕ) :
    HonestRowsWit (trivData k) (fun _ _ => 0) trivWit where
  tdeg _ _ _ _ := by simp [trivWit, trivData]
  mainFixed _ _ _ _ _ := rfl
  rows b g _ := rowsOk_triv k b g

/-- **With the entering sum `0` the numerator of the empty circuit is zero.** -/
theorem numOf_triv_eq_zero (k : ℕ) (β γ α : Fp3Model) (A : Fin 0 → Fp3Model) :
    numOf (default : Circuit Goldilocks) k 0 1 trivLayout (fun _ => 0) β γ α 0 A = 0 := by
  rw [numOf_eq_fold]
  refine foldAlpha_eq_zero _ _ fun i => ?_
  by_cases hi : i < (default : Circuit Goldilocks).graph.zeros.size
  · rw [default_zeros] at hi; simp at hi
  · obtain ⟨j, rfl⟩ : ∃ j, i = (default : Circuit Goldilocks).graph.zeros.size + j :=
      ⟨i - (default : Circuit Goldilocks).graph.zeros.size, by omega⟩
    rw [getD_constraintValsSel_logup, default_lookups]
    refine getD_logupValues_nil _ _ _ _ _ _ _ _ _ (fun j' hj' => ?_) j
    have hd := numPublics_getD_in (w := 1) β γ 0 A 0 ⟨j', hj'⟩
    have he := numPublics_getD_out (w := 1) β γ 0 A 0 ⟨j', hj'⟩
    have hacc : accAt A 0 = inAcc 0 A 0 := by simp [accAt, inAcc]
    simp only at hd he
    simp [numRow, trivLayout, numDelta, Array.getD_eq_getD_getElem?, hj']
    rw [← Array.getD_eq_getD_getElem?, ← Array.getD_eq_getD_getElem?, hd, he, hacc,
      _root_.sub_self]
    simp

/-- **The numerator of the empty circuit fits the quotient**, for every `S`. -/
theorem numDegOk_triv {S : ℕ} (k : ℕ) (β γ α : Fp3Model) :
    NumDegOk ((trivShape k).circuit (S := S) (numAtOf (P := 0) (trivData k) β γ α 0)) := by
  intro c A f U _ _
  obtain rfl : c = 0 := Subsingleton.elim _ _
  have h0 :
      ((trivShape k).circuit (S := S) (numAtOf (P := 0) (trivData k) β γ α 0)).Num 0 A = 0 :=
    numOf_triv_eq_zero k β γ α A
  rw [h0, HidingMulti.numPolyM, map_zero, natDegree_zero]
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)

/-- **`HHonest` for the circuit of every record with entering sum `0`.** -/
theorem hHonest_triv {S k : ℕ} (hS : 1 ≤ S) (hk : 2 ≤ k ∧ k ≤ 32) (b g α : Fp3Model) :
    HHonest ((trivShape k).circuit (S := S) (numAtOf (trivData k) b g α 0))
      (trivWit b g).1 (trivWit b g).2 :=
  hHonest_of_rowsOk (trivShape k) (trivShape_ok hk) (trivData k) (fun _ => rfl)
    (fun p => p.elim0) hS
    b g α 0 (trivWit b g) ((honestRowsWit_triv k).tdeg b g)
    (rowsOk_triv k b g) (numDegOk_triv k b g α)

/-- With no claims the entering sum is zero. -/
theorem accBG_nil (b g : Fp3Model) : accBG #[] b g = 0 := by
  unfold accBG
  split
  · exact GoldilocksExt3.toModel_zero
  · rfl

/-- **`wholeRel` holds with `εL = 0`** for the zero witness and a statement with no claims. -/
theorem wholeRel_triv {S k kOpen mw mo nR : ℕ} (hS : 1 ≤ S) (hk : 2 ≤ k ∧ k ≤ 32)
    (Num₀ : NumFam 1 1 0) (pk : ProvingKey) (s : KStmt) (hs : s.1 = #[])
    (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) s.2) :
    wholeRel ((trivShape k).circuit (S := S) Num₀) (numOfRec (numAtOf (trivData k)))
      (fun _ => s.1) pk (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk) 0
      s trivWit := by
  have hw : HonestRowsWit (trivData k) (accBG s.1) trivWit := by
    refine ⟨(honestRowsWit_triv k).tdeg, (honestRowsWit_triv k).mainFixed, fun b g _ => ?_⟩
    rw [hs, accBG_nil]
    exact rowsOk_triv k b g
  have h := wholeRel_of_honest (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
    (trivShape k) (trivShape_ok hk) (trivData k) (fun _ => rfl) (fun p => p.elim0) hS Num₀ pk
    (fun _ => s.1) s trivWit rfl hcov hw (fun b g α => by
      rw [hs, accBG_nil]
      exact numDegOk_triv k b g α)
  simpa [trivData, default_lookups] using h

end Instance

end Cryptix.CertiFRI.Zk.WholeProof
