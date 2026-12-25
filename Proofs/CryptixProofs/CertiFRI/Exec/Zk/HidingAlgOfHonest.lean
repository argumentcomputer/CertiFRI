import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonestRow
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLay
import CryptixProofs.CertiFRI.Theory.Stark.QuotientHonest
import CryptixProofs.CertiFRI.Theory.Stark.CompletenessEvents
import CryptixProofs.CertiFRI.P3.PinnedWalkStep

/-!
# Honest witnesses for the circuit of a record, and the obligation of `wholeRel`

The numerators of the batch are `numOf` of the circuits `D.circ` (`numAtOf`), and the circuit of
a record is the shape `sh` with the numerators at its challenges `β`, `γ`, `α` and its entering
sum. This file states what an honest witness is and proves that it discharges the honesty part
of `wholeRel` outside a fraction `(#lookups · rows) / p ^ 3` of the pairs `(β, γ)`.

## The honest witness

`HonestRowsWit D acc wt`, for the witness `wt` as a function of `(β, γ)`:

* `tdeg`: the columns are polynomials of degree below the trace height (the interpolants of the
  rows of the trace);
* `mainFixed`: the main columns do not depend on `(β, γ)` (`MainFixed`): the prover commits to
  stage 1 before drawing `(β, γ)`;
* `rows`: at every `(β, γ)` where no lookup message of a row is zero (`LookupBad` of the
  arguments of the lookups, read off the columns at `(0, 0)`), every row of every circuit satisfies
  `RowOk`: the zeros of the graph vanish, and the lookup constraints vanish with the honest
  boundary term, the difference of the honest sums `wt.2` leaving and entering the circuit, the
  first circuit entering with `acc β γ`. For a circuit whose zeros and lookups read neither the
  lookup columns nor the public values, `RowOk` for one public value of the sums is `RowOk` for
  all; it is required for all.

## The theorems

* `hHonest_of_rowsOk`: rows satisfying `RowOk` give `HHonest` for the circuit of the shape, when
  every published sum enters a later circuit (`p + 1 < n`) and the numerators fit the quotient
  (`NumDegOk`, a condition on the circuits and the number `S` of quotient slices).
* `avg_not_hHonest_le`: an honest witness is dishonest at most at the pairs `(β, γ)` that make a
  lookup message vanish: a fraction at most `(lookupArgs …).length / p ^ 3`, and
  `length_lookupArgs`: that length is `∑ c, 2 ^ k c · #lookups c`.
* `wholeRel_of_honest`: **`wholeRel`** for the concrete numerators and record map, with
  `εL = (∑ c, 2 ^ k c · #lookups c) / p ^ 3`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Polynomial

variable {n w S P R : ℕ}

/-! ## The numerators of the batch -/

section Data

/-- The circuits of a batch: the constraint graph, the log trace height, the positions of the
columns and the fixed columns of each circuit. -/
structure NumData (n w : ℕ) where
  circ : Fin n → Circuit Goldilocks
  k : Fin n → ℕ
  cl : Fin n → ColLayout w
  fixed : Fin n → ℕ → Fp3Model[X]

/-- **The numerators of the batch** at the challenges `β`, `γ`, `α` and the entering sum `acc0`:
circuit `c` has `numOf` at position `c`. -/
noncomputable def numAtOf (D : NumData n w) :
    Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P :=
  fun β γ α acc0 c A => numOf (D.circ c) (D.k c) c.val n (D.cl c) (D.fixed c) β γ α acc0 A

/-- Every row of every circuit satisfies `RowOk`, for every value of the published sums. -/
def RowsOk (D : NumData n w) (β γ acc0 : Fp3Model) (wt : Wit n w P) : Prop :=
  ∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ A : Fin P → Fp3Model,
    RowOk (D.circ c) (D.k c) c.val n (D.cl c) (D.fixed c) β γ acc0 A wt.2
      (fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ r))
      (fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ (r + 1))) r

/-- The numerators fit the quotient: for columns of degree below twice their trace height and
masks of degree below twice the mask height, the numerator of circuit `c` has degree below
`(S + 1)` times its trace height. -/
def NumDegOk (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) : Prop :=
  ∀ (c : Fin n) (A : Fin P → Fp3Model) (f : Fin w → GoldilocksField[X])
    (U : Fin P × Fin 3 → GoldilocksField[X]),
    (∀ i, (f i).natDegree < 2 * C.N (C.lay c)) → (∀ l, (U l).natDegree < 2 * C.N C.lm) →
      (HidingMulti.numPolyM (C.g (C.lay c)) (C.Num c A) f U).natDegree <
        (S + 1) * C.N (C.lay c)

end Data

/-! ## Rows satisfying `RowOk` give `HHonest` -/

section Honest

/-- A blinded column takes the values of the column on the trace domain. -/
theorem eval_blindBase_of_pow {N : ℕ} {t : GoldilocksField[X]} {b : ℕ}
    (r : Fin b → GoldilocksField) {y : GoldilocksField} (hy : y ^ N = 1) :
    (blindBase N t r).eval y = t.eval y := by
  simp [blindBase, hy]

/-- The coordinates of a published sum are those of the honest sum plus the mask values. -/
theorem fp3CoordEquiv_accs (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (hb : C.basis = fp3Basis) (A₀ : Fin P → Fp3Model)
    (U : Fin P → Fin 3 → GoldilocksField[X]) (p : Fin P) (j : Fin 3) :
    fp3CoordEquiv (accs C A₀ U p) j = fp3CoordEquiv (A₀ p) j + (U p j).eval 1 := by
  classical
  rw [accs, hb, ← Module.Basis.equivFun_ofEquivFun fp3CoordEquiv, ← fp3Basis, map_add, Pi.add_apply,
    map_sum, Finset.sum_apply]
  congr 1
  simp only [map_smul, Pi.smul_apply, Module.Basis.equivFun_self, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The vanishing polynomial of a layer, mapped to the extension. -/
theorem map_den (k : ℕ) :
    ((X ^ (2 ^ k) - C 1 : GoldilocksField[X])).map (algebraMap GoldilocksField Fp3Model) =
      X ^ (2 ^ k) - 1 := by
  simp

/-- **Rows satisfying `RowOk` give `HHonest`** for the circuit of the shape with the numerators
of the batch, when every published sum enters a later circuit and the numerators fit the
quotient. -/
theorem hHonest_of_rowsOk (sh : HShape n R) (hok : sh.Ok) (D : NumData n w)
    (hk : ∀ c, D.k c = sh.logN (sh.lay c)) (hP : ∀ p : Fin P, p.val + 1 < n) (hS : 1 ≤ S)
    (β γ α acc0 : Fp3Model) (wt : Wit n w P) (htdeg : ∀ c i, (wt.1 c i).natDegree < 2 ^ D.k c)
    (hrows : RowsOk D β γ acc0 wt)
    (hdeg : NumDegOk (sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0))) :
    HHonest (sh.circuit (S := S) (numAtOf D β γ α acc0)) wt.1 wt.2 := by
  set Cc := sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0) with hCdef
  have hN : ∀ c, Cc.N (Cc.lay c) = 2 ^ D.k c := fun c => by rw [hk c]; rfl
  have hNpos : ∀ c, 0 < Cc.N (Cc.lay c) := fun c => by rw [hN c]; exact Nat.two_pow_pos _
  have hk32 : ∀ c, D.k c ≤ 32 := fun c => by rw [hk c]; exact (hok _).2
  have hdvd : ∀ (b : (c : Fin n) → Fin w → Fin (Cc.N (Cc.lay c)) → GoldilocksField)
      (u : Fin P → Fin 3 → Fin (2 * Cc.N Cc.lm) → GoldilocksField) c,
      (Cc.Den c).map (algebraMap GoldilocksField Fp3Model) ∣
        HidingMulti.numPolyM (Cc.g (Cc.lay c)) (Cc.Num c (accs Cc wt.2 (masks u)))
          (cols Cc wt.1 b c) (fun pj => masks u pj.1 pj.2) := by
    intro b u c
    have hg := isPrimitiveRoot_twoAdicGen_K (hk32 c)
    have hgF : IsPrimitiveRoot (twoAdicGen (D.k c)) (2 ^ D.k c) :=
      goldilocks_twoAdicGenerator_isPrimitiveRoot (D.k c) (hk32 c)
    have hden : (Cc.Den c).map (algebraMap GoldilocksField Fp3Model) = X ^ (2 ^ D.k c) - 1 := by
      show ((X ^ (2 ^ sh.logN (sh.lay c)) - C 1 : GoldilocksField[X])).map _ = _
      rw [← hk c, map_den]
    have hgc : Cc.g (Cc.lay c) = twoAdicGen (D.k c) := by rw [hk c]; rfl
    rw [hden]
    refine ⟨_, (vanishing_mul_divByMonic hg (Nat.two_pow_pos _) fun r hr => ?_).symm⟩
    have hy : ∀ m, (twoAdicGen (D.k c) ^ m) ^ Cc.N (Cc.lay c) = 1 := fun m => by
      rw [hN c, ← pow_mul, mul_comm, pow_mul, hgF.pow_eq_one, one_pow]
    rw [← map_pow, HidingMulti.eval_numPolyM, numAtM_eq_evAt, hgc]
    have hcur : (fun i => (cols Cc wt.1 b c i).eval (twoAdicGen (D.k c) ^ r)) =
        fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ r) :=
      funext fun i => eval_blindBase_of_pow _ (hy r)
    have hnxt : (fun i => (cols Cc wt.1 b c i).eval (twoAdicGen (D.k c) * twoAdicGen (D.k c) ^ r))
        = fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ (r + 1)) := by
      funext i
      rw [← pow_succ']
      exact eval_blindBase_of_pow _ (hy (r + 1))
    rw [hcur, hnxt]
    refine evAt_numOf_eq_zero (D.circ c) (hk32 c) c.isLt hP (D.cl c) (D.fixed c) β γ α acc0
      (accs Cc wt.2 (masks u)) wt.2 hr _ _ _ (fun hb p j => ?_) (hrows c r hr _)
    by_cases hn : 1 < n
    · have hr0 : r = 0 := by rw [hb, bumpRow, ite_eq_left hn]
      rw [fp3CoordEquiv_accs Cc rfl, hr0, pow_zero]
    · exact absurd (hP p) (by omega)
  refine ⟨fun c i => by rw [hN c]; exact htdeg c i, hdvd, fun b u c => ?_⟩
  have hm : (Cc.Den c).Monic := (hShapeOk_circuit sh hok hS _).denMonic c
  have hdegN :
      ((Cc.Den c).map (algebraMap GoldilocksField Fp3Model)).natDegree = Cc.N (Cc.lay c) := by
    rw [natDegree_map]
    show (X ^ (2 ^ sh.logN (sh.lay c)) - C 1 : GoldilocksField[X]).natDegree = _
    rw [natDegree_X_pow_sub_C]
    rfl
  have hlt := hdeg c (accs Cc wt.2 (masks u)) (cols Cc wt.1 b c) (fun pj => masks u pj.1 pj.2)
    (fun i => Hiding.natDegree_blindBase_lt (hNpos c) (by rw [hN c]; exact htdeg c i) _)
    (fun l => natDegree_polyOfFin_lt (by show 0 < 2 * 2 ^ sh.logN sh.lm; positivity) _)
  refine lt_of_le_of_lt (degree_le_natDegree) ?_
  rw [quot, natDegree_divByMonic _ (hm.map _), hdegN]
  have h1 : 1 * Cc.N (Cc.lay c) ≤ S * Cc.N (Cc.lay c) := Nat.mul_le_mul_right _ hS
  have h2 := add_one_mul S (Cc.N (Cc.lay c))
  exact_mod_cast (show _ < S * Cc.N (Cc.lay c) by omega)

end Honest

/-! ## The pairs `(β, γ)` that make a lookup message vanish -/

section Bad

/-- The arguments of the lookups of every row of every circuit, read off the columns `t` (the
row without public values). -/
noncomputable def lookupArgs (D : NumData n w) (t : Fin n → Fin w → GoldilocksField[X]) :
    List (List Fp3Model) :=
  (List.finRange n).flatMap fun c => (List.range (2 ^ D.k c)).flatMap fun r =>
    (D.circ c).graph.lookups.toList.map fun l => l.args.toList.map fun a =>
      (sweep ιK (D.circ c).graph.nodes
        (rowAt (P := P) (D.circ c) (D.k c) (D.cl c) (D.fixed c) #[] (twoAdicGen (D.k c) ^ r)
          (fun i => (t c i).eval (twoAdicGen (D.k c) ^ r))
          (fun i => (t c i).eval (twoAdicGen (D.k c) ^ (r + 1))))).getD a 0

/-- **The number of lookup messages**: one per lookup and row. -/
theorem length_lookupArgs (D : NumData n w) (t : Fin n → Fin w → GoldilocksField[X]) :
    (lookupArgs (P := P) D t).length = ∑ c, 2 ^ D.k c * (D.circ c).graph.lookups.size := by
  simp [lookupArgs, List.length_flatMap, Fin.sum_univ_def]

/-- An indicator implied by a property of fraction at most `ε` has average at most `ε`. -/
theorem avg_ind_le_of_fractionLE {X : Type} [Fintype X] [Nonempty X] {p q : X → Prop} {ε : ℝ}
    (h : FractionLE p ε) (hq : ∀ x, q x → p x) : avg (fun x => DecodeZk.ind (q x)) ≤ ε := by
  classical
  obtain ⟨B, hB, hmem⟩ := h
  have hpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  refine (avg_mono (g := fun x => if x ∈ B then (1 : ℝ) else 0) fun x => ?_).trans ?_
  · unfold DecodeZk.ind
    by_cases hx : q x
    · rw [ite_eq_left hx, ite_eq_left (hmem x (hq x hx))]
    · rw [ite_eq_right hx]
      split <;> norm_num
  · rw [avg_indicator, Finset.filter_mem_eq_inter, Finset.univ_inter, div_le_iff₀ hpos]
    exact hB

end Bad

/-! ## The honest witness and `wholeRel` -/

section Wit

/-- **An honest witness** for the batch `D`, the first circuit entering with `acc β γ`. -/
structure HonestRowsWit (D : NumData n w) (acc : Fp3Model → Fp3Model → Fp3Model)
    (wt : WitBG n w P) : Prop where
  tdeg : ∀ b g c i, ((wt b g).1 c i).natDegree < 2 ^ D.k c
  mainFixed : MainFixed D.cl wt
  rows : ∀ b g, ¬ LookupBad (lookupArgs (P := P) D (wt 0 0).1) b g → RowsOk D b g (acc b g) (wt b g)

/-- The entering sum of the claims `cls` at the model challenges `(b, g)`. -/
noncomputable def accBG (cls : ByteZk.Claims) (b g : Fp3Model) : Fp3Model := by
  classical
  exact if h : ∃ e : GoldilocksExt3 × GoldilocksExt3,
      GoldilocksExt3.toModel e.1 = b ∧ GoldilocksExt3.toModel e.2 = g
    then accOf cls h.choose.1 h.choose.2 else 0

/-- The entering sum of a record is `accBG` at its challenges. -/
theorem toRec_acc0 {kOpen mw mo nR q lg : ℕ} (cls : ByteZk.Claims) (c : RunChal) :
    (toRec kOpen mw mo nR q lg cls c).acc0 =
      accBG cls (GoldilocksExt3.toModel c.stark.beta) (GoldilocksExt3.toModel c.stark.gamma) := by
  classical
  have hex : ∃ e : GoldilocksExt3 × GoldilocksExt3,
      GoldilocksExt3.toModel e.1 = GoldilocksExt3.toModel c.stark.beta ∧
        GoldilocksExt3.toModel e.2 = GoldilocksExt3.toModel c.stark.gamma :=
    ⟨(c.stark.beta, c.stark.gamma), rfl, rfl⟩
  rw [accBG, dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  rw [PinnedWalk.goldilocksExt3_toModel_injective h1,
    PinnedWalk.goldilocksExt3_toModel_injective h2]
  rfl

/-- **The honest witness is dishonest only where a lookup message vanishes**: the fraction of
the pairs `(β, γ)` at which some record fails `HHonest` is at most the number of lookup messages
over `p ^ 3`. -/
theorem avg_not_hHonest_le {kOpen mw mo nR : ℕ} (sh : HShape n R) (hok : sh.Ok)
    (D : NumData n w) (hk : ∀ c, D.k c = sh.logN (sh.lay c)) (hP : ∀ p : Fin P, p.val + 1 < n)
    (hS : 1 ≤ S) (Num₀ : NumFam n w P) (pk : ProvingKey) (cls : ByteZk.Claims)
    (wt : WitBG n w P) (hw : HonestRowsWit D (accBG cls) wt)
    (hdeg : ∀ b g α, NumDegOk (sh.circuit (S := S) (numAtOf (P := P) D b g α (accBG cls b g)))) :
    avg (fun bg : Fp3Model × Fp3Model => DecodeZk.ind (¬ ∀ c : RunChal,
      (GoldilocksExt3.toModel c.stark.beta, GoldilocksExt3.toModel c.stark.gamma) = bg →
        HHonest (circOf (sh.circuit (S := S) Num₀) (numOfRec (numAtOf D))
          (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c))
          (wt bg.1 bg.2).1 (wt bg.1 bg.2).2)) ≤
      (∑ c, 2 ^ D.k c * (D.circ c).graph.lookups.size : ℕ) / (Goldilocks.order : ℝ) ^ 3 := by
  rw [← length_lookupArgs (P := P) D (wt 0 0).1, ← DecodeZk.card_fp3Model_real]
  refine avg_ind_le_of_fractionLE (fractionLE_lookupBad _) fun bg hbad => ?_
  by_contra hgood
  apply hbad
  intro c hc
  have hrows := hw.rows bg.1 bg.2 hgood
  rw [← hc] at hrows ⊢
  have key := hHonest_of_rowsOk sh hok D hk hP hS _ _ (GoldilocksExt3.toModel c.stark.alpha) _ _
    (hw.tdeg _ _) hrows (hdeg _ _ _)
  rw [show circOf (sh.circuit (S := S) Num₀) (numOfRec (numAtOf D))
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c) =
    sh.circuit (S := S) (numAtOf D (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      pk cls c).beta (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c).gamma
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c).alpha
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c).acc0) from rfl,
    toRec_acc0]
  exact key

/-- **`wholeRel` for an honest witness**, with the concrete numerators and record map and
`εL = (∑ c, 2 ^ k c · #lookups c) / p ^ 3`. -/
theorem wholeRel_of_honest {kOpen mw mo nR : ℕ} (sh : HShape n R) (hok : sh.Ok)
    (D : NumData n w) (hk : ∀ c, D.k c = sh.logN (sh.lay c)) (hP : ∀ p : Fin P, p.val + 1 < n)
    (hS : 1 ≤ S) (Num₀ : NumFam n w P) (pk : ProvingKey)
    (claimsOf : WitBG n w P → ByteZk.Claims) (s : KStmt) (wt : WitBG n w P)
    (hcl : claimsOf wt = s.1) (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) s.2)
    (hw : HonestRowsWit D (accBG s.1) wt)
    (hdeg : ∀ b g α, NumDegOk (sh.circuit (S := S) (numAtOf (P := P) D b g α (accBG s.1 b g)))) :
    wholeRel (sh.circuit (S := S) Num₀) (numOfRec (numAtOf D)) claimsOf pk
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk)
      ((∑ c, 2 ^ D.k c * (D.circ c).graph.lookups.size : ℕ) / (Goldilocks.order : ℝ) ^ 3)
      s wt :=
  ⟨hcl, hcov, avg_not_hHonest_le sh hok D hk hP hS Num₀ pk s.1 wt hw hdeg⟩

end Wit

end Cryptix.CertiFRI.Zk.WholeProof
