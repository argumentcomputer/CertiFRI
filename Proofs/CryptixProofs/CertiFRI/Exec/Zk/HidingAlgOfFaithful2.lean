import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFaithful
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfConcrete2
import CryptixProofs.CertiFRI.Exec.MultiArity.TensorExec
import CryptixProofs.CertiFRI.Exec.HonestTensor.ChecksMulti
import CryptixProofs.CertiFRI.Theory.MultiArity.Fold
import CryptixProofs.CertiFRI.Poly

/-!
# The shifted honest engine is faithful to the multi-arity verifier

Row `rr` of the codeword of round `i` of `algHonest2` holds the values of layer `P_i` at the
shifted points `t_i · u`, `u` the unshifted points `domainPoint (cum_i) (rr · 2 ^ a + s)`; so the
row holds the values at `u` of `g(X) = P_i(t_i · X)`. The verifier's fold of the row with `β`
(`foldRowMulti`, `foldRowMultiM_eq_foldAtPow`) is the value at `u' = u ^ (2 ^ a)` of the
arity-`2 ^ a` fold of `g`, which is `fold_{β t_i}(P_i)` read at `t_i ^ (2 ^ a) · u' =
t_{i+1} · u'` (`foldPolyArity_comp`). The verifier adds `β ^ (2 ^ a)` times its reduced opening
at the shifted point `s · u'`; layer `i + 1` adds `β ^ (2 ^ a)` times the roll-in
`W_i(sc_i · X)` at `t_{i+1} · u'`, which is `W_i(s · u')` (`recSc_mul_recT`). So the chain after
round `i` is `P_i(t_i · u_i)`, the entry of row `i` at the query position, and after the last
round it is `P_R(t_R · u_R)`, the final polynomial `P_R(t_R · X)` at the unshifted final point.

The premises: the schedule has positive arities summing to at most the log size `≤ 32` of the
first domain and at most `nR` rounds; the verifier's reduced openings at the shifted query
points are the values there of the top polynomial and of the reduced openings of the record
(`RollInsAgree`); the last layer has fewer than `D` coefficients.

* `foldPolyArity_comp`: `fold_β(P(t · X)) = fold_{β t}(P)(t ^ m · X)`;
* `chain_eval_gen`, `chain_eval`: the chain after round `i` is `P_i(t_i · u_i)`;
* `friFaithful_honest2`: **`FriFaithful`** for the shifted honest engine;
* `HonestFriFaithful2`, `honestFriFaithful2`: the same for every witness, randomness and run.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## Folding a rescaled polynomial -/

section Algebra

variable {K : Type} [Field K]

theorem coeff_comp_C_mul_X (P : K[X]) (a : K) (n : ℕ) :
    (P.comp (C a * X)).coeff n = a ^ n * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial k b =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow,
      coeff_monomial, Finsupp.single_apply]
    by_cases h : n = k
    · subst h
      simp [mul_comm]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The coefficient `n` of the fold of arity `m`: `Σ_{j<m} γ ^ j · P_{m n + j}`. -/
theorem coeff_foldPoly {m : ℕ} (hm : 0 < m) (γ : K) (P : K[X]) (n : ℕ) :
    (Zk.foldPoly m γ P).coeff n = ∑ j : Fin m, γ ^ j.val * P.coeff (m * n + j.val) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, hp, hq, ← Finset.sum_add_distrib]
    simp only [coeff_add, mul_add]
  | monomial k a =>
    rw [Zk.foldPoly_monomial, coeff_monomial, Finsupp.single_apply]
    simp only [coeff_monomial, Finsupp.single_apply]
    by_cases h : n = k / m
    · rw [ite_eq_left h, Finset.sum_eq_single (⟨k % m, Nat.mod_lt _ hm⟩ : Fin m)]
      · have hk : m * n + k % m = k := by rw [h]; exact Nat.div_add_mod k m
        rw [hk, ite_eq_left rfl]
      · intro j _ hj
        rw [ite_eq_right, mul_zero]
        intro hk
        apply hj
        have := ((Nat.div_mod_unique hm).mpr ⟨by omega, j.isLt⟩ :
          k / m = n ∧ k % m = j.val).2
        exact Fin.ext this.symm
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [ite_eq_right h]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [ite_eq_right, mul_zero]
      intro hk
      exact h ((Nat.div_mod_unique hm).mpr ⟨by omega, j.isLt⟩ : k / m = n ∧ k % m = j.val).1.symm

/-- **Folding a rescaled polynomial**: `fold_β(P(t · X)) = fold_{β t}(P)(t ^ m · X)`. -/
theorem foldPolyArity_comp {m : ℕ} (hm : 0 < m) (β t : K) (P : K[X]) :
    foldPolyArity m β (P.comp (C t * X)) = (Zk.foldPoly m (β * t) P).comp (C (t ^ m) * X) := by
  ext n
  rw [coeff_comp_C_mul_X, coeff_foldPoly hm, foldPolyArity, finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul, coeff_splitPart (Nat.pos_iff_ne_zero.mp hm), coeff_comp_C_mul_X, pow_add,
    pow_mul, mul_pow]
  ring

/-- The polynomial of the first `D` coefficients of a polynomial of degree below `D`. -/
theorem polyOfCoeffs_range {Q : K[X]} {D : ℕ} (hQ : Q.natDegree < D) :
    polyOfCoeffs ((List.range D).map Q.coeff) = Q := by
  ext k
  rw [coeff_polyOfCoeffs]
  by_cases hk : k < D
  · simp [List.getD_eq_getElem?_getD, hk]
  · rw [List.getD_eq_default _ _ (by simp; omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]

end Algebra

/-! ## Field elements and points -/

section Points

theorem toZMod_gOf (x : GoldilocksField) : Goldilocks.toZMod (gOf x) = x := by
  have hx : x.val < Goldilocks.order := x.val_lt
  have hp : Goldilocks.order < 2 ^ 64 := by unfold Goldilocks.order; decide
  have hto : (x.val % Goldilocks.order).toUInt64.toNat = x.val := by
    rw [Nat.mod_eq_of_lt hx]
    show x.val % 2 ^ 64 = x.val
    exact Nat.mod_eq_of_lt (by omega)
  unfold gOf Goldilocks.ofNat
  rw [Goldilocks.toZMod_ofUInt64, hto, ZMod.natCast_zmod_val]

theorem toModel_eOf (y : Fp3Model) : GoldilocksExt3.toModel (eOf y) = y := by
  cases y
  simp only [eOf, GoldilocksExt3.toModel, toZMod_gOf]

/-- The coset shift `s` in the extension. -/
noncomputable abbrev sK : Fp3Model :=
  algebraMap GoldilocksField Fp3Model (Goldilocks.toZMod TwoAdicOps.cosetShift)

/-- The generator of the first domain in the extension. -/
noncomputable abbrev omK (nLog : ℕ) : Fp3Model :=
  algebraMap GoldilocksField Fp3Model (Goldilocks.toZMod (Goldilocks.twoAdicGenerator nLog))

/-- The unshifted point `k` of level `j`, in the extension. -/
noncomputable def ptU (nLog j k : ℕ) : Fp3Model :=
  algebraMap GoldilocksField Fp3Model
    (Goldilocks.toZMod (Fri.domainPoint (F := Goldilocks) nLog j k))

theorem isPrimitiveRoot_omK {nLog : ℕ} (h : nLog ≤ 32) :
    IsPrimitiveRoot (omK nLog) (2 ^ nLog) :=
  (goldilocks_twoAdicGenerator_isPrimitiveRoot nLog h).map_of_injective
    (algebraMap GoldilocksField Fp3Model).injective

theorem ptU_eq {nLog j : ℕ} (hj : j ≤ nLog) (k : ℕ) :
    ptU nLog j k = pointOfIndex (omK nLog) nLog (nLog - j) k := by
  unfold ptU Fri.domainPoint pointOfIndex
  rw [Nat.sub_sub_self hj]
  show goldilocksBase_refines_fp3.toModel _ = _
  rw [Exec.toModel_fieldPow, Exec.toModel_fieldPow]
  rfl

theorem friPt_alg (pub : SinglePublic) (i k : ℕ) :
    algebraMap GoldilocksField Fp3Model (friPt pub i k) =
      recT pub i * ptU (pubLogMaxHeight pub) (cumLogArity (pubSchedule pub) i) k := by
  unfold friPt recT ptU
  rw [map_mul]

theorem ldePoint_alg (nLog j idx : ℕ) :
    algebraMap GoldilocksField Fp3Model (DecodeZk.ldePoint nLog j idx) =
      sK * ptU nLog j (idx >>> j) := by
  unfold DecodeZk.ldePoint ptU
  rw [Goldilocks.toZMod_mul, map_mul]

end Points

/-! ## Rows and roll-ins -/

section Rows

/-- The row placed from its own entry at `pos` and the other entries is the row. -/
theorem placeRowMulti_siblingsAt {row : Array Ext} {a pos : ℕ} (hsize : row.size = 2 ^ a)
    (hpos : pos < 2 ^ a) :
    placeRowMulti (2 ^ a) (row.getD pos 0) (siblingsAt row a pos) pos = row := by
  unfold placeRowMulti siblingsAt
  refine Array.ext (by rw [Array.size_ofFn, hsize]) fun r h1 h2 => ?_
  rw [Array.size_ofFn] at h1
  simp only [Array.getElem_ofFn]
  split_ifs with h0 h3
  · subst h0
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
  · have hlt : r < 2 ^ a - 1 := by omega
    simp [Array.getD_eq_getD_getElem?, hlt, h3, h2]
  · have hlt : r - 1 < 2 ^ a - 1 := by omega
    have hn : ¬ (r - 1 < pos) := by omega
    have hr : r - 1 + 1 = r := by omega
    simp [Array.getD_eq_getD_getElem?, hlt, hn, hr, h2]

/-- The unscaled reduced opening of layer `j`: the top polynomial at `j = 0`, the `j - 1`-th
roll-in after. -/
noncomputable def rollAt {R : ℕ} (Wf : Fin R → Fp3Model[X]) (G : Fp3Model[X]) (j : ℕ) :
    Fp3Model[X] :=
  if j = 0 then G else if h : j - 1 < R then Wf ⟨j - 1, h⟩ else 0

/-- The rescaled roll-in of layer `i + 1` at `t_{i+1} · u` is the unscaled one at `s · u`. -/
theorem eval_mrRescale_recSc {R : ℕ} (pub : SinglePublic) (Wf : Fin R → Fp3Model[X])
    (G : Fp3Model[X]) (i : ℕ) (u : Fp3Model) :
    (Zk.mrRescale (recSc pub R) Wf (i + 1)).eval (recT pub (i + 1) * u) =
      (rollAt Wf G (i + 1)).eval (sK * u) := by
  unfold Zk.mrRescale rollAt
  rw [ite_eq_right (Nat.succ_ne_zero i)]
  simp only [Nat.add_sub_cancel]
  split
  · next h =>
    rw [eval_comp, eval_mul, eval_C, eval_X, ← mul_assoc]
    exact congrArg (fun y => (Wf ⟨i, h⟩).eval (y * u)) (recSc_mul_recT pub ⟨i, h⟩)
  · simp

end Rows

/-! ## The chain of the shifted honest engine -/

section Chain

variable {n w S P R WR kOpen mw mo nR : ℕ}

/-- The reduced openings of query `t` of the verifier on the algebraic part of `a` at `c`, as
`foldChainAt` computes them, with the first domain and the schedule of the key. -/
def rosAt (pk : ProvingKey) (a : HidingAlg) (c : RunChal) (t : ℕ) : Array Ext :=
  let cl := claimsOfRun pk.pub (srAt c) (a.opened c.stark)
  let shape := claimShape cl
  let params := pk.pub.sys.fri
  let part := algPartAt pk a c
  reducedOpeningsTensorMulti (F := Goldilocks) (pubLogMaxHeight pk.pub) (pubSchedule pk.pub)
    (fun r => levelOpenings params.logBlowup shape (pubLogMaxHeight pk.pub)
      (cumLogArity (pubSchedule pk.pub) r)) c.sched
    (claimPoints cl) (claimValues cl) (part.inputRows.map fun o => o.getD t #[])
    (c.indices.getD t 0)

/-- The sibling values of query `t` in round `i`. -/
def sibsAt (pk : ProvingKey) (a : HidingAlg) (c : RunChal) (t i : ℕ) : Array Ext :=
  ((algPartAt pk a c).siblings.getD i #[]).getD t #[]

/-- The fold chain of query `t`, with the first domain and the schedule of the key. -/
def chainOf (pk : ProvingKey) (a : HidingAlg) (c : RunChal) (t : ℕ) : ℕ → Ext × List (Array Ext) :=
  foldChainMulti (F := Goldilocks) (pubLogMaxHeight pk.pub) (pubSchedule pk.pub) (rosAt pk a c t)
    (sibsAt pk a c t) c.betas (c.indices.getD t 0)

theorem foldChainAt_eq (pk : ProvingKey) (a : HidingAlg) (c : RunChal) (t : ℕ) :
    foldChainAt pk a c t = chainOf pk a c t := by
  unfold foldChainAt chainOf rosAt sibsAt
  simp only [scheduleOfShape_claimsOfRun, logMaxHeight_claimsOfRun]

theorem sibsAt_eq (pk : ProvingKey) (a : HidingAlg) (c : RunChal) {t i : ℕ}
    (ht : t < pk.pub.sys.fri.numQueries) (hi : i < (pubSchedule pk.pub).length) :
    sibsAt pk a c t i =
      siblingsAt ((frozenRound a c i).row
          (c.indices.getD t 0 >>> cumLogArity (pubSchedule pk.pub) (i + 1)))
        ((pubSchedule pk.pub).getD i 1)
        ((c.indices.getD t 0 >>> cumLogArity (pubSchedule pk.pub) i) %
          2 ^ (pubSchedule pk.pub).getD i 1) := by
  unfold sibsAt algPartAt
  simp only [scheduleOfShape_claimsOfRun]
  simp [Array.getD_eq_getD_getElem?, hi, ht, sibVals, frozenRound]

theorem recBeta_toRec {q lg : ℕ} (cls : ByteZk.Claims) (c : RunChal) {i : ℕ} (hi : i < nR) :
    recBeta (toRec kOpen mw mo nR q lg cls c) i = GoldilocksExt3.toModel (c.betas.getD i 0) := by
  unfold recBeta
  rw [dite_eq_left hi]
  rfl

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (D : ℕ)
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal)

/-- Entry `s` of row `rr` of the frozen round `i` of the shifted honest engine. -/
theorem frozenRound_honest2_getD (i rr s : ℕ) (hs : s < 2 ^ (pubSchedule pk.pub).getD i 1) :
    ((frozenRound (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl
        pre L W (recSc pk.pub R) D claimsOf wt r) c i).row rr).getD s 0 =
      eOf ((layerOf2 pk.pub C₀ numAt L (recSc pk.pub R) wt r
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c) i).eval
          (algebraMap GoldilocksField Fp3Model
            (friPt pk.pub i (rr * 2 ^ (pubSchedule pk.pub).getD i 1 + s)))) := by
  show (honestFri2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L (recSc pk.pub R) wt r
      c.stark c.sched (betasBefore c.betas i) i rr).getD s 0 = _
  unfold honestFri2
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range (show s < 2 ^ arityAt pk.pub i from hs), Option.map_some,
    Option.getD_some]
  rw [layerOf_betasBefore2]
  rfl

theorem size_frozenRound_honest2 (i rr : ℕ) :
    ((frozenRound (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl
        pre L W (recSc pk.pub R) D claimsOf wt r) c i).row rr).size =
      2 ^ (pubSchedule pk.pub).getD i 1 := by
  show (honestFri2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L (recSc pk.pub R) wt r
      c.stark c.sched (betasBefore c.betas i) i rr).size = _
  simp [honestFri2, arityAt]

/-- **The verifier's reduced openings at the shifted query points are the values there of the
top polynomial and of the reduced openings of the record.** -/
def RollInsAgree : Prop :=
  ∀ t < pk.pub.sys.fri.numQueries, ∀ j ≤ (pubSchedule pk.pub).length,
    GoldilocksExt3.toModel ((rosAt pk (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo)
        (nR := nR) pk C₀ numAt cl pre L W (recSc pk.pub R) D claimsOf wt r) c t).getD j 0) =
      (rollAt (topOf pk.pub C₀ numAt L wt r
          (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).2
        (topOf pk.pub C₀ numAt L wt r
          (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).1
        j).eval
        (algebraMap GoldilocksField Fp3Model (DecodeZk.ldePoint (pubLogMaxHeight pk.pub)
          (cumLogArity (pubSchedule pk.pub) j) (c.indices.getD t 0)))

/-- **The fold chain walks the shifted layers.** Row `rr` of round `i` holds the values of `P_i`
at the shifted points `T_i · u`, `T_0 = s`, `T_{i+1} = T_i ^ (2 ^ a_i)`; the siblings are the
other entries of the row the query reads; layer `i + 1` is the fold of arity `2 ^ a_i` of `P_i`
with `β_i · T_i` plus `β_i ^ (2 ^ a_i)` times a roll-in `V_{i+1}` whose value at `T_{i+1} · u` is
that of `U_{i+1}` at `s · u`; and the reduced opening of round `j` is `U_j` at `s · u_j`, with
`U_0 = P_0`. Then the chain after round `i` is `P_i` at `T_i · u_i`. -/
theorem chain_eval_gen (N : ℕ) (l : List ℕ) (ros : Array Ext) (sibs : ℕ → Array Ext)
    (betas : Array Ext) (idx : ℕ) (T : ℕ → Fp3Model) (Pl V U : ℕ → Fp3Model[X])
    (rowF : ℕ → ℕ → Array Ext) (hn : N ≤ 32) (hsum : l.sum ≤ N) (hpos : ∀ a ∈ l, 0 < a)
    (hT0 : T 0 = sK) (hTs : ∀ i < l.length, T (i + 1) = T i ^ 2 ^ l.getD i 1)
    (hrow : ∀ i rr s, s < 2 ^ l.getD i 1 → GoldilocksExt3.toModel ((rowF i rr).getD s 0) =
      (Pl i).eval (T i * ptU N (cumLogArity l i) (rr * 2 ^ l.getD i 1 + s)))
    (hsize : ∀ i rr, (rowF i rr).size = 2 ^ l.getD i 1)
    (hsibs : ∀ i < l.length, sibs i = siblingsAt (rowF i (idx >>> cumLogArity l (i + 1)))
      (l.getD i 1) ((idx >>> cumLogArity l i) % 2 ^ l.getD i 1))
    (hP0 : Pl 0 = U 0)
    (hPs : ∀ i < l.length, Pl (i + 1) =
      Zk.foldPoly (2 ^ l.getD i 1) (GoldilocksExt3.toModel (betas.getD i 0) * T i) (Pl i) +
        C (GoldilocksExt3.toModel (betas.getD i 0) ^ 2 ^ l.getD i 1) * V (i + 1))
    (hV : ∀ i < l.length, ∀ u, (V (i + 1)).eval (T (i + 1) * u) = (U (i + 1)).eval (sK * u))
    (hro : ∀ j ≤ l.length, GoldilocksExt3.toModel (ros.getD j 0) =
      (U j).eval (sK * ptU N (cumLogArity l j) (idx >>> cumLogArity l j))) :
    ∀ i ≤ l.length,
      GoldilocksExt3.toModel (foldChainMulti (F := Goldilocks) N l ros sibs betas idx i).1 =
        (Pl i).eval (T i * ptU N (cumLogArity l i) (idx >>> cumLogArity l i)) := by
  have hω := isPrimitiveRoot_omK hn
  intro i
  induction i with
  | zero =>
    intro _
    show GoldilocksExt3.toModel (ros.getD 0 0) = _
    rw [hro 0 (Nat.zero_le _), hP0, hT0]
  | succ i ih =>
    intro hi
    have hi' : i < l.length := hi
    have hcum : cumLogArity l (i + 1) = cumLogArity l i + l.getD i 1 :=
      cumLogArity_succ_getD hi'
    have hapos : 0 < l.getD i 1 := by
      rw [List.getD_eq_getElem _ _ hi']
      exact hpos _ (List.getElem_mem hi')
    have hka : cumLogArity l i + l.getD i 1 ≤ N := hcum ▸ (cumLogArity_le_sum l (i + 1)).trans hsum
    have hposlt : (idx >>> cumLogArity l i) % 2 ^ l.getD i 1 < 2 ^ l.getD i 1 :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have hgk := Exec.HonestTensor.shiftRight_eq_group idx (cumLogArity l i) (l.getD i 1)
    have hentry : ∀ s < 2 ^ l.getD i 1,
        GoldilocksExt3.toModel ((rowF i (idx >>> (cumLogArity l i + l.getD i 1))).getD s 0) =
        (Pl i).eval (T i * pointOfIndex (omK N) N (N - cumLogArity l i)
          ((idx >>> (cumLogArity l i + l.getD i 1)) * 2 ^ l.getD i 1 + s)) := by
      intro s hs
      rw [hrow i _ s hs, ptU_eq (by omega)]
    have hprev : (foldChainMulti (F := Goldilocks) N l ros sibs betas idx i).1 =
        (rowF i (idx >>> (cumLogArity l i + l.getD i 1))).getD
          ((idx >>> cumLogArity l i) % 2 ^ l.getD i 1) 0 := by
      apply PinnedWalk.goldilocksExt3_toModel_injective
      rw [ih hi'.le, hentry _ hposlt, ptU_eq (by omega), ← hgk]
    have hrowE : placeRowMulti (2 ^ l.getD i 1)
        (foldChainMulti (F := Goldilocks) N l ros sibs betas idx i).1 (sibs i)
        ((idx >>> cumLogArity l i) % 2 ^ l.getD i 1) =
        rowF i (idx >>> (cumLogArity l i + l.getD i 1)) := by
      rw [hsibs i hi', hcum, hprev]
      exact placeRowMulti_siblingsAt (hsize _ _) hposlt
    have hstep : (foldChainMulti (F := Goldilocks) N l ros sibs betas idx (i + 1)).1 =
        foldRowMulti (F := Goldilocks) N (l.getD i 1) (cumLogArity l i)
          (idx >>> (cumLogArity l i + l.getD i 1)) (betas.getD i 0)
          (placeRowMulti (2 ^ l.getD i 1)
            (foldChainMulti (F := Goldilocks) N l ros sibs betas idx i).1 (sibs i)
            ((idx >>> cumLogArity l i) % 2 ^ l.getD i 1)) +
        fieldPowTwo (betas.getD i 0) (l.getD i 1) * ros.getD (i + 1) 0 := rfl
    have hF : GoldilocksExt3.toModel (foldRowMulti (F := Goldilocks) N (l.getD i 1)
        (cumLogArity l i) (idx >>> (cumLogArity l i + l.getD i 1)) (betas.getD i 0)
        (rowF i (idx >>> (cumLogArity l i + l.getD i 1)))) =
        foldRowMultiM (omK N) N (l.getD i 1) (cumLogArity l i)
          (idx >>> (cumLogArity l i + l.getD i 1)) (GoldilocksExt3.toModel (betas.getD i 0))
          ((rowF i (idx >>> (cumLogArity l i + l.getD i 1))).map GoldilocksExt3.toModel) :=
      Exec.toModel_foldRowMulti goldilocksExt3_fieldModel N _ _ _ _ _ hka
    have hfold := foldRowMultiM_eq_foldAtPow hω hapos hka
      (groupIdx := idx >>> (cumLogArity l i + l.getD i 1))
      (fun y => (Pl i).eval (T i * y)) (GoldilocksExt3.toModel (betas.getD i 0))
      ((rowF i (idx >>> (cumLogArity l i + l.getD i 1))).map GoldilocksExt3.toModel)
      (fun s hs => by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem
          (by rw [hsize]; exact hs), Option.map_some, Option.getD_some]
        have := hentry s hs
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsize]; exact hs),
          Option.getD_some] at this
        exact this)
    have hζ := Domain.isPrimitiveRoot_generator hω (show l.getD i 1 ≤ N by omega)
    have h2 : (2 : Fp3Model) ≠ 0 := Domain.two_ne_zero_of_isPrimitiveRoot hω (by omega)
    have hm : ((2 ^ l.getD i 1 : ℕ) : Fp3Model) ≠ 0 := by
      push_cast
      exact pow_ne_zero _ h2
    have hx0 : pointOfIndex (omK N) N (N - cumLogArity l i)
        ((idx >>> (cumLogArity l i + l.getD i 1)) * 2 ^ l.getD i 1) ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero _ (hω.ne_zero (by positivity)))
    have hfa := foldAtPow_eq_eval_foldPolyArity hζ (Nat.two_pow_pos _) hm
      (f := fun y => (Pl i).eval (T i * y)) (p := (Pl i).comp (C (T i) * X))
      (GoldilocksExt3.toModel (betas.getD i 0)) hx0
      (fun s => by simp only [eval_comp, eval_mul, eval_C, eval_X])
    have hpow : pointOfIndex (omK N) N (N - cumLogArity l i)
        ((idx >>> (cumLogArity l i + l.getD i 1)) * 2 ^ l.getD i 1) ^ 2 ^ l.getD i 1 =
        ptU N (cumLogArity l (i + 1)) (idx >>> cumLogArity l (i + 1)) := by
      rw [pointOfIndex_pow_two_pow hω (Nat.sub_le N _) (by omega), hcum, ptU_eq hka,
        Nat.shiftRight_eq_div_pow ((idx >>> _) * _), Nat.mul_div_cancel _ (Nat.two_pow_pos _),
        Nat.sub_sub]
    have hp2 : GoldilocksExt3.toModel (fieldPowTwo (betas.getD i 0) (l.getD i 1)) =
        GoldilocksExt3.toModel (betas.getD i 0) ^ 2 ^ l.getD i 1 :=
      Exec.toModel_fieldPowTwo goldilocksExt3_refines _ _
    rw [hstep, GoldilocksExt3.toModel_add, GoldilocksExt3.toModel_mul, hrowE, hF, hfold, hfa,
      foldPolyArity_comp (Nat.two_pow_pos _), eval_comp, eval_mul, eval_C, eval_X, hpow,
      ← hTs i hi', hp2, hro (i + 1) hi, hPs i hi', eval_add, eval_mul, eval_C, hV i hi']

/-- **The chain after round `i` is layer `i` at the shifted query point.** -/
theorem chain_eval (hn : pubLogMaxHeight pk.pub ≤ 32)
    (hsum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub)
    (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) (hnR : (pubSchedule pk.pub).length ≤ nR)
    (hro : RollInsAgree (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L
      W D claimsOf wt r c) {t : ℕ} (ht : t < pk.pub.sys.fri.numQueries) :
    ∀ i ≤ (pubSchedule pk.pub).length,
      GoldilocksExt3.toModel (chainOf pk (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo)
          (nR := nR) pk C₀ numAt cl pre L W (recSc pk.pub R) D claimsOf wt r) c t i).1 =
        (layerOf2 pk.pub C₀ numAt L (recSc pk.pub R) wt r
          (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c) i).eval
          (recT pk.pub i * ptU (pubLogMaxHeight pk.pub) (cumLogArity (pubSchedule pk.pub) i)
            (c.indices.getD t 0 >>> cumLogArity (pubSchedule pk.pub) i)) := by
  refine chain_eval_gen _ _ _ _ _ _ (recT pk.pub) _
    (Zk.mrRescale (recSc pk.pub R) (topOf pk.pub C₀ numAt L wt r
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).2)
    (rollAt (topOf pk.pub C₀ numAt L wt r
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).2
      (topOf pk.pub C₀ numAt L wt r
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).1)
    (fun i rr => (frozenRound (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk
      C₀ numAt cl pre L W (recSc pk.pub R) D claimsOf wt r) c i).row rr)
    hn hsum hpos (recT_zero pk.pub) (fun i hi => recT_succ pk.pub hi) ?_ ?_
    (fun i hi => sibsAt_eq pk _ c ht hi) rfl ?_
    (fun i _ u => eval_mrRescale_recSc pk.pub _ _ i u) ?_
  · intro i rr s hs
    rw [frozenRound_honest2_getD pk C₀ numAt cl pre L W D claimsOf wt r c i rr s hs, toModel_eOf,
      friPt_alg]
  · intro i rr
    exact size_frozenRound_honest2 pk C₀ numAt cl pre L W D claimsOf wt r c i rr
  · intro i hi
    unfold layerOf2
    rw [Zk.mrLayer_succ]
    have hA2 : Zk.mrArity (recRs2 pk.pub
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)) i =
        2 ^ (pubSchedule pk.pub).getD i 1 := by
      unfold Zk.mrArity
      rw [recRs2_getD, ite_eq_left hi]
    have hC2 : Zk.mrChal (recRs2 pk.pub
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)) i =
        GoldilocksExt3.toModel (c.betas.getD i 0) * recT pk.pub i := by
      unfold Zk.mrChal
      rw [recRs2_getD, ite_eq_left hi, recBeta_toRec (claimsOf wt) c (by omega)]
    rw [hA2, hC2]
    unfold recCw
    rw [recBeta_toRec (claimsOf wt) c (by omega)]
  · intro j hj
    rw [hro t ht j hj, ldePoint_alg]

/-- **The shifted honest engine is faithful to the verifier** at the run challenges `c`. -/
theorem friFaithful_honest2 (hn : pubLogMaxHeight pk.pub ≤ 32)
    (hsum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub)
    (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) (hnR : (pubSchedule pk.pub).length ≤ nR)
    (hro : RollInsAgree (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L
      W D claimsOf wt r c)
    (hdeg : (layerOf2 pk.pub C₀ numAt L (recSc pk.pub R) wt r
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)
      (pubSchedule pk.pub).length).natDegree < D) :
    FriFaithful pk (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl
      pre L W (recSc pk.pub R) D claimsOf wt r) c := by
  intro t ht
  have hch := chain_eval pk C₀ numAt cl pre L W D claimsOf wt r c hn hsum hpos hnR hro ht
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [foldChainAt_eq]
    apply PinnedWalk.goldilocksExt3_toModel_injective
    rw [hch i hi.le, frozenRound_honest2_getD pk C₀ numAt cl pre L W D claimsOf wt r c _ _ _
      (Nat.mod_lt _ (Nat.two_pow_pos _)), toModel_eOf, friPt_alg,
      cumLogArity_succ_getD hi, ← Exec.HonestTensor.shiftRight_eq_group]
  · rw [foldChainAt_eq]
    apply PinnedWalk.goldilocksExt3_toModel_injective
    have hQ : ((layerOf2 pk.pub C₀ numAt L (recSc pk.pub R) wt r
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)
        (pubSchedule pk.pub).length).comp (C (finT pk.pub) * X)).natDegree < D := by
      refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_) hdeg
      rw [coeff_comp_C_mul_X, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hk), mul_zero]
    have hH : ∀ (arr : Array Ext) (e : Ext), GoldilocksExt3.toModel (horner arr e) =
        (polyOfCoeffs (arr.toList.map GoldilocksExt3.toModel)).eval
          (GoldilocksExt3.toModel e) :=
      fun arr e => Refines.horner_eq_eval goldilocksExt3_refines arr e
    have hE : ∀ d : Goldilocks, GoldilocksExt3.toModel (ExtensionOps.embed d) =
        algebraMap GoldilocksField Fp3Model (Goldilocks.toZMod d) :=
      fun d => goldilocksExt3_fieldModel.embed d
    rw [hH, hE, hch _ le_rfl]
    show _ = (polyOfCoeffs ((honestFin2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L (recSc pk.pub R) D
          wt r c.stark c.sched c.betas).toList.map GoldilocksExt3.toModel)).eval _
    unfold honestFin2
    rw [layerOf2_recAt_betas]
    simp only [List.map_map, Function.comp_def, toModel_eOf]
    rw [polyOfCoeffs_range hQ, eval_comp, eval_mul, eval_C, eval_X, finT, cumLogArity_length]
    rfl

end Chain

/-! ## For every witness, randomness and run -/

section Honest

variable {n w S P R WR kOpen mw mo nR : ℕ}

/-- **The shifted honest engine is faithful to the verifier** at every witness, randomness and
run challenges. -/
def HonestFriFaithful2 (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (D : ℕ)
    (claimsOf : WitBG n w P → ByteZk.Claims) : Prop :=
  ∀ (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal),
    FriFaithful pk
      (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W
        (recSc pk.pub R) D claimsOf wt r) c

/-- `HonestFriFaithful2` from the shape of the key, the agreement of the reduced openings and
the degree of the last layer, at every witness, randomness and run. -/
theorem honestFriFaithful2 (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (D : ℕ)
    (claimsOf : WitBG n w P → ByteZk.Claims) (hn : pubLogMaxHeight pk.pub ≤ 32)
    (hsum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub)
    (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) (hnR : (pubSchedule pk.pub).length ≤ nR)
    (hro : ∀ (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal),
      RollInsAgree (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W D
        claimsOf wt r c)
    (hdeg : ∀ (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal),
      (layerOf2 pk.pub C₀ numAt L (recSc pk.pub R) wt r
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)
        (pubSchedule pk.pub).length).natDegree < D) :
    HonestFriFaithful2 (WR := WR) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt
      cl pre L W D claimsOf := fun wt r c =>
  friFaithful_honest2 pk C₀ numAt cl pre L W D claimsOf wt r c hn hsum hpos hnR (hro wt r c)
    (hdeg wt r c)

end Honest

end Cryptix.CertiFRI.Zk.WholeProof
