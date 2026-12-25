import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonest
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfReproducePer

/-!
# Honest witnesses for the circuit of a record, per-circuit widths and slices

`HidingAlgOfHonest.lean` for the model `HCircuitPer`: circuit `c` has `w c` columns laid out by
`D.cl c` (`NumDataPer`), its numerator is `numOf` at position `c` (`numAtOf`, that is
`numAtOfPer`), and it splits its quotient into `S c` slices.

* `hHonest_of_rowsOk`: rows satisfying `RowOk` give `HHonest` for the per-circuit circuit of the
  shape, when every published sum enters a later circuit and every numerator fits its own
  quotient (`NumDegOkPer`, degree below `(S c + 1) · N`);
* `HonestRowsWit`: the honest witness;
* `avg_not_hHonest_le`: an honest witness is dishonest at most at the pairs `(β, γ)` that make a
  lookup message vanish;
* `wholeRel_of_honest`: `wholeRel` for the per-circuit numerators and record map.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Zk.HidingHeightsPer Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Zk.WholeProof
open Polynomial

variable {n : ℕ} {w S : Fin n → ℕ} {P R : ℕ}

/-! ## The numerators of the batch -/

section Data

/-- **The numerators of the batch** at the challenges `β`, `γ`, `α` and the entering sum `acc0`:
circuit `c` has `numOf` at position `c`, on its own columns. -/
noncomputable def numAtOf (D : NumDataPer n w) :
    Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P :=
  fun β γ α acc0 => numAtOfPer D β γ α acc0

/-- Every row of every circuit satisfies `RowOk`, for every value of the published sums. -/
def RowsOk (D : NumDataPer n w) (β γ acc0 : Fp3Model) (wt : Wit n w P) : Prop :=
  ∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ A : Fin P → Fp3Model,
    RowOk (D.circ c) (D.k c) c.val n (D.cl c) (D.fixed c) β γ acc0 A wt.2
      (fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ r))
      (fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ (r + 1))) r

end Data

/-! ## Rows satisfying `RowOk` give `HHonest` -/

section Honest

/-- The coordinates of a published sum are those of the honest sum plus the mask values. -/
theorem fp3CoordEquiv_accs (C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (hb : C.basis = fp3Basis) (A₀ : Fin P → Fp3Model)
    (U : Fin P → Fin 3 → GoldilocksField[X]) (p : Fin P) (j : Fin 3) :
    fp3CoordEquiv (accs C A₀ U p) j = fp3CoordEquiv (A₀ p) j + (U p j).eval 1 := by
  classical
  rw [accs, hb, ← Module.Basis.equivFun_ofEquivFun fp3CoordEquiv, ← fp3Basis, map_add,
    Pi.add_apply, map_sum, Finset.sum_apply]
  congr 1
  simp only [map_smul, Pi.smul_apply, Module.Basis.equivFun_self, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Rows satisfying `RowOk` give `HHonest`** for the per-circuit circuit of the shape with the
numerators of the batch, when every published sum enters a later circuit and every numerator
fits its quotient of `S c` slices. -/
theorem hHonest_of_rowsOk (sh : HShape n R) (hok : sh.Ok) (D : NumDataPer n w)
    (hk : ∀ c, D.k c = sh.logN (sh.lay c)) (hP : ∀ p : Fin P, p.val + 1 < n)
    (hS : ∀ c, 1 ≤ S c)
    (β γ α acc0 : Fp3Model) (wt : Wit n w P) (htdeg : ∀ c i, (wt.1 c i).natDegree < 2 ^ D.k c)
    (hrows : RowsOk D β γ acc0 wt)
    (hdeg : NumDegOkPer (sh.circuitPer (S := S) (numAtOf (P := P) D β γ α acc0))) :
    HHonest (sh.circuitPer (S := S) (numAtOf D β γ α acc0)) wt.1 wt.2 := by
  set Cc := sh.circuitPer (S := S) (numAtOf (P := P) D β γ α acc0) with hCdef
  have hN : ∀ c, Cc.N (Cc.lay c) = 2 ^ D.k c := fun c => by rw [hk c]; rfl
  have hNpos : ∀ c, 0 < Cc.N (Cc.lay c) := fun c => by rw [hN c]; exact Nat.two_pow_pos _
  have hk32 : ∀ c, D.k c ≤ 32 := fun c => by rw [hk c]; exact (hok _).2
  have hdvd : ∀ (b : (c : Fin n) → Fin (w c) → Fin (Cc.N (Cc.lay c)) → GoldilocksField)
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
  have h1 : 1 * Cc.N (Cc.lay c) ≤ S c * Cc.N (Cc.lay c) := Nat.mul_le_mul_right _ (hS c)
  have h2 := add_one_mul (S c) (Cc.N (Cc.lay c))
  exact_mod_cast (show _ < S c * Cc.N (Cc.lay c) by omega)

end Honest

/-! ## The pairs `(β, γ)` that make a lookup message vanish -/

section Bad

/-- The arguments of the lookups of every row of every circuit, read off the columns `t`. -/
noncomputable def lookupArgs (D : NumDataPer n w)
    (t : (c : Fin n) → Fin (w c) → GoldilocksField[X]) : List (List Fp3Model) :=
  (List.finRange n).flatMap fun c => (List.range (2 ^ D.k c)).flatMap fun r =>
    (D.circ c).graph.lookups.toList.map fun l => l.args.toList.map fun a =>
      (sweep ιK (D.circ c).graph.nodes
        (rowAt (P := P) (D.circ c) (D.k c) (D.cl c) (D.fixed c) #[] (twoAdicGen (D.k c) ^ r)
          (fun i => (t c i).eval (twoAdicGen (D.k c) ^ r))
          (fun i => (t c i).eval (twoAdicGen (D.k c) ^ (r + 1))))).getD a 0

/-- **The number of lookup messages**: one per lookup and row. -/
theorem length_lookupArgs (D : NumDataPer n w)
    (t : (c : Fin n) → Fin (w c) → GoldilocksField[X]) :
    (lookupArgs (P := P) D t).length = ∑ c, 2 ^ D.k c * (D.circ c).graph.lookups.size := by
  simp [lookupArgs, List.length_flatMap, Fin.sum_univ_def]

end Bad

/-! ## The honest witness and `wholeRel` -/

section Wit

/-- **An honest witness** for the batch `D`, the first circuit entering with `acc β γ`. -/
structure HonestRowsWit (D : NumDataPer n w) (acc : Fp3Model → Fp3Model → Fp3Model)
    (wt : WitBG n w P) : Prop where
  tdeg : ∀ b g c i, ((wt b g).1 c i).natDegree < 2 ^ D.k c
  mainFixed : MainFixed D.cl wt
  rows : ∀ b g, ¬ LookupBad (lookupArgs (P := P) D (wt 0 0).1) b g →
    RowsOk D b g (acc b g) (wt b g)

/-- **The honest witness is dishonest only where a lookup message vanishes**: the fraction of
the pairs `(β, γ)` at which some record fails `HHonest` is at most the number of lookup messages
over `p ^ 3`. -/
theorem avg_not_hHonest_le {kOpen mw mo nR : ℕ} (sh : HShape n R) (hok : sh.Ok)
    (D : NumDataPer n w) (hk : ∀ c, D.k c = sh.logN (sh.lay c))
    (hP : ∀ p : Fin P, p.val + 1 < n)
    (hS : ∀ c, 1 ≤ S c) (Num₀ : NumFam n w P) (pk : ProvingKey) (cls : ByteZk.Claims)
    (wt : WitBG n w P) (hw : HonestRowsWit D (accBG cls) wt)
    (hdeg : ∀ b g α, NumDegOkPer (sh.circuitPer (S := S)
      (numAtOf (P := P) D b g α (accBG cls b g)))) :
    avg (fun bg : Fp3Model × Fp3Model => DecodeZk.ind (¬ ∀ c : RunChal,
      (GoldilocksExt3.toModel c.stark.beta, GoldilocksExt3.toModel c.stark.gamma) = bg →
        HHonest (circOf (sh.circuitPer (S := S) Num₀) (numOfRec (numAtOf D))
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
  rw [show circOf (sh.circuitPer (S := S) Num₀) (numOfRec (numAtOf D))
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c) =
    sh.circuitPer (S := S) (numAtOf D (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      pk cls c).beta (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c).gamma
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c).alpha
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c).acc0) from rfl,
    toRec_acc0]
  exact key

/-- **`wholeRel` for an honest witness**, with the per-circuit numerators and record map and
`εL = (∑ c, 2 ^ k c · #lookups c) / p ^ 3`. -/
theorem wholeRel_of_honest {kOpen mw mo nR : ℕ} (sh : HShape n R) (hok : sh.Ok)
    (D : NumDataPer n w) (hk : ∀ c, D.k c = sh.logN (sh.lay c))
    (hP : ∀ p : Fin P, p.val + 1 < n)
    (hS : ∀ c, 1 ≤ S c) (Num₀ : NumFam n w P) (pk : ProvingKey)
    (claimsOf : WitBG n w P → ByteZk.Claims) (s : KStmt) (wt : WitBG n w P)
    (hcl : claimsOf wt = s.1) (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) s.2)
    (hw : HonestRowsWit D (accBG s.1) wt)
    (hdeg : ∀ b g α, NumDegOkPer (sh.circuitPer (S := S)
      (numAtOf (P := P) D b g α (accBG s.1 b g)))) :
    wholeRel (sh.circuitPer (S := S) Num₀) (numOfRec (numAtOf D)) claimsOf pk
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk)
      ((∑ c, 2 ^ D.k c * (D.circ c).graph.lookups.size : ℕ) / (Goldilocks.order : ℝ) ^ 3)
      s wt :=
  ⟨hcl, hcov, avg_not_hHonest_le sh hok D hk hP hS Num₀ pk s.1 wt hw hdeg⟩

end Wit

end Cryptix.CertiFRI.Zk.WholeProofPer
