import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFixWithin
import Cryptix.CertiFRI.P3.ZkInputLevels

/-!
# The witness batches of the level match

The part of the first three batches in the level polynomial of round `j` (`hw` of
`levelMatch3_of`) is level `j` of the model. Both sides are sums of terms
`C(weight) · deepQuot(column, point)`:

* the model's level `h` (`realW` at `h`, plus `rDeep` at `h = 0`) sums over the terms `Tm`: every
  column `(c, i)` of a circuit of layer `h` at `ζ` and at `g ζ`, every quotient slice coordinate
  of such a circuit, every mask coordinate on the mask layer, every randomizer column on layer
  `0` (`witW_add_eq`, `rDeep_eq_sum`); its weights are those of the record at the opening group
  and column the layout names (`tmAddr`);
* the verifier's level sums over the opening groups of the reference shape outside batch `3`
  and their columns (`lvlPolyIf_ne3_eq`).

`LayMatch` names, for every term of a layer, its opening group and column: the batch, the
matrix and the column of the term's polynomial among the honest columns of the group, and the
group's point; the named groups and columns are the verifier's terms of the level, each named
once. Columns of a circuit outside its main and lookup columns are named nowhere and carry weight
`0` (`PhantomOut`-like). The record's weights are the verifier's when every group of the level
has an index below `mo` and at most `mw` columns (`coverB` outside batch `3`).

Past the last layer `R` the first three batches open nothing (`noInputPast`), when every log
degree of the first three batches is a layer height plus one (`inAtLayersB`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Polynomial

/-! ## Generic sums -/

theorem sum_zipIdx_map {α M : Type*} [AddCommMonoid M] (d : α) (f : α × ℕ → M) :
    ∀ (l : List α) (s : ℕ),
      ((l.zipIdx s).map f).sum = ∑ k ∈ Finset.range l.length, f (l.getD k d, s + k)
  | [], _ => by simp
  | a :: l, s => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, sum_zipIdx_map d f l (s + 1),
      List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [List.getD_cons_succ]
      congr 2
      omega

theorem sum_subtype_ite {ι M : Type*} [Fintype ι] [AddCommMonoid M] (p : ι → Prop)
    [DecidablePred p] (f : ι → M) : ∑ x : Subtype p, f x = ∑ x, if p x then f x else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := p) (Finset.univ.filter p)
    (fun x => by simp) f]

theorem getElem?_flatMap_three {β α : Type*} (g : β → List α) (hg : ∀ b, (g b).length = 3) :
    ∀ (l : List β) (i k : ℕ), k < 3 →
      (l.flatMap g)[i * 3 + k]? = l[i]?.bind fun b => (g b)[k]?
  | [], _, _, _ => by simp
  | a :: l, 0, k, hk => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [hg]; omega)]
    simp
  | a :: l, i + 1, k, hk => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hg]; omega), hg,
      show (i + 1) * 3 + k - 3 = i * 3 + k by rw [Nat.add_mul]; omega,
      getElem?_flatMap_three g hg l i k hk]
    simp

/-- Coordinate `k` of item `p` of `flat3` sits at `3 p + k`. -/
theorem getD_flat3 {m : ℕ} {α : Type} (f : Fin m → Fin 3 → α) (d : α) (p : Fin m)
    (k : Fin 3) : (flat3 f).getD (p.val * 3 + k.val) d = f p k := by
  unfold flat3
  rw [List.getD_eq_getElem?_getD,
    getElem?_flatMap_three _ (fun _ => by simp) _ _ _ k.isLt]
  simp

/-! ## The DEEP quotient of the randomizer is linear -/

section Rand

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- **The randomizer's DEEP quotient is the sum of the DEEP quotients of its columns.** -/
theorem rDeep_eq_sum (ζ : K) {W D : ℕ} (c : Fin W → K) (R : Fin W → Fin D → F) :
    rDeep ζ c R = ∑ i, C (c i) * deepQuot (polyOfFin (R i)) ζ := by
  have hne : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
  refine mul_left_cancel₀ hne ?_
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (X - C ζ), X_sub_C_mul_deepQuot]
  unfold rDeep
  rw [mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot])]
  simp [rComb, mul_sub, Finset.sum_sub_distrib, eval_finsetSum, eval_map_algebraMap]

end Rand

/-! ## The model's level as a sum of terms -/

section Model

variable {F K : Type} [Field F] [Field K] [Algebra F K] {n w S P R WR : ℕ}

/-- The terms of a level of the model: a column at `ζ` (`false`) or at `g ζ` (`true`), a
quotient slice coordinate, a mask coordinate, a randomizer column. -/
abbrev Tm (n w S P WR : ℕ) : Type :=
  ((Fin n × Fin w) × Bool) ⊕ ((Fin n × (Fin S × Fin 3)) ⊕ ((Fin P × Fin 3) ⊕ Fin WR))

/-- The term lies on layer `h`. -/
def tmOn (Cc : HCircuit F K 3 n w S P R) (h : Fin (R + 1)) : Tm n w S P WR → Prop
  | .inl (ci, _) => Cc.lay ci.1 = h
  | .inr (.inl ck) => Cc.lay ck.1 = h
  | .inr (.inr (.inl _)) => Cc.lm = h
  | .inr (.inr (.inr _)) => h = 0

instance (Cc : HCircuit F K 3 n w S P R) (h : Fin (R + 1)) : DecidablePred (tmOn (WR := WR) Cc h) :=
  fun t => by
    rcases t with _ | _ | _ | _ <;> (unfold tmOn; infer_instance)

/-- The value of a term on layer `h`, zero off it. -/
noncomputable def tmVal (Cc : HCircuit F K 3 n w S P R) (ch : HChal Cc WR) (h : Fin (R + 1))
    (f : Fin n → Fin w → F[X]) (cs : Fin n → Fin S × Fin 3 → F[X]) (U : Fin P → Fin 3 → F[X])
    (Rp : Fin WR → F[X]) (t : Tm n w S P WR) : K[X] :=
  if tmOn Cc h t then
    match t with
    | .inl (ci, b) => if b then C (ch.wZg ci) * deepQuot (f ci.1 ci.2) (zg ch h)
        else C (ch.wZ ci) * deepQuot (f ci.1 ci.2) ch.ζ
    | .inr (.inl ck) => C (ch.wS ck) * deepQuot (cs ck.1 ck.2) ch.ζ
    | .inr (.inr (.inl pj)) => C (ch.wM pj) * deepQuot (U pj.1 pj.2) ch.ζ
    | .inr (.inr (.inr i)) => C (ch.cR i) * deepQuot (Rp i) ch.ζ
  else 0

/-- **Level `h` of the model is the sum of its terms.** -/
theorem witW_add_eq (Cc : HCircuit F K 3 n w S P R) (ch : HChal Cc WR) (h : Fin (R + 1))
    (f : Fin n → Fin w → F[X]) (cs : Fin n → Fin S × Fin 3 → F[X]) (U : Fin P → Fin 3 → F[X])
    (Rp : Fin WR → F[X]) :
    witW ch h f cs U + (if h = 0 then ∑ i, C (ch.cR i) * deepQuot (Rp i) ch.ζ else 0) =
      ∑ t, tmVal Cc ch h f cs U Rp t := by
  simp only [witW, deepBatch, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    Sum.elim_inl, Sum.elim_inr]
  rw [sum_subtype_ite (M := K[X]) (fun ci : Fin n × Fin w => Cc.lay ci.1 = h)
      (fun ci => C (ch.wZ ci) * deepQuot (f ci.1 ci.2) ch.ζ +
        C (ch.wZg ci) * deepQuot (f ci.1 ci.2) (zg ch h)),
    sum_subtype_ite (M := K[X]) (fun ck : Fin n × (Fin S × Fin 3) => Cc.lay ck.1 = h)
      (fun ck => C (ch.wS ck) * deepQuot (cs ck.1 ck.2) ch.ζ),
    sum_subtype_ite (M := K[X]) (fun _ : Fin P × Fin 3 => Cc.lm = h)
      (fun pj => C (ch.wM pj) * deepQuot (U pj.1 pj.2) ch.ζ)]
  simp only [tmVal, tmOn]
  rw [add_assoc, add_assoc]
  simp only [Fintype.sum_prod_type, ite_true, Bool.false_eq_true, ite_false]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_))
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [add_comm]
  · by_cases hh : h = 0 <;> simp [hh]

end Model

/-! ## The verifier's level as a sum of terms -/

section Verifier

/-- An opening group, as a default. -/
def noRef : OpeningRef := ⟨0, 0, 0, 0, 0, 0⟩

/-- **The verifier's terms of a level outside batch `3`**: the opening groups `k` and their
columns. -/
def vT (ops : List OpeningRef) : Finset (Σ _ : ℕ, ℕ) :=
  ((Finset.range ops.length).filter fun k => (ops.getD k noRef).batch ≠ 3).sigma
    fun k => Finset.range (ops.getD k noRef).width

/-- **The part of the first three batches of a level polynomial is the sum of its terms.** -/
theorem lvlPolyIf_ne3_eq (Pc : ℕ → ℕ → ℕ → GoldilocksField[X]) (sched : TensorSchedule Ext)
    (pts : Array Ext) (ops : List OpeningRef) :
    lvlPolyIf (· ≠ 3) Pc sched pts ops = ∑ x ∈ vT ops,
      C (DecodeZk.decWeight (tcOf sched) x.1 x.2) *
        deepQuot (Pc (ops.getD x.1 noRef).batch (ops.getD x.1 noRef).matrix x.2)
          (GoldilocksExt3.toModel (pts.getD (ops.getD x.1 noRef).pointIdx 0)) := by
  unfold lvlPolyIf vT
  rw [sum_zipIdx_map noRef _ ops 0, Finset.sum_sigma, Finset.sum_filter]
  simp only [zero_add]

theorem mem_zipIdx_getD {ops : List OpeningRef} {k : ℕ} (hk : k < ops.length) :
    (ops.getD k noRef, k) ∈ ops.zipIdx := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp⟩

theorem getD_mem {ops : List OpeningRef} {k : ℕ} (hk : k < ops.length) :
    ops.getD k noRef ∈ ops := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

end Verifier

/-! ## Reindexing -/

/-- **Two sums agree when the live terms of the first are those of the second, each once**, and
the other terms of the first vanish. -/
theorem sum_reindex {ι κ M : Type*} [Fintype ι] [AddCommMonoid M] (u : ι → M) (T : Finset κ)
    (v : κ → M) (e : ι → κ) (live : ι → Prop) [DecidablePred live]
    (hdead : ∀ i, ¬ live i → u i = 0) (hmem : ∀ i, live i → e i ∈ T)
    (hinj : ∀ i i', live i → live i' → e i = e i' → i = i')
    (hsurj : ∀ t ∈ T, ∃ i, live i ∧ e i = t) (hval : ∀ i, live i → u i = v (e i)) :
    ∑ i, u i = ∑ t ∈ T, v t := by
  rw [← Finset.sum_filter_of_ne (p := live) fun i _ hne => by_contra fun h => hne (hdead i h)]
  refine Finset.sum_bij (fun i _ => e i) (fun i hi => hmem i (Finset.mem_filter.mp hi).2)
    (fun i hi i' hi' h => hinj i i' (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2 h)
    (fun t ht => ?_) (fun i hi => hval i (Finset.mem_filter.mp hi).2)
  obtain ⟨i, hi, rfl⟩ := hsurj t ht
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

/-! ## The layout of the terms -/

section Layout

variable {n w S P R WR : ℕ}

/-- **The opening group and column the layout names for a term.** -/
def tmAddr (L : DecodeZk.Layout n w S P R) : Tm n w S P WR → Σ _ : ℕ, ℕ
  | .inl (ci, b) => if b then ⟨L.oZg ci, L.cZg ci⟩ else ⟨L.oZ ci, L.cZ ci⟩
  | .inr (.inl ck) => ⟨L.oS ck, L.cS ck⟩
  | .inr (.inr (.inl pj)) => ⟨L.oM pj, L.cM pj⟩
  | .inr (.inr (.inr i)) => ⟨L.oR, i.val⟩

/-- A term is live unless it is a column outside the circuit's main and lookup columns. -/
def tmLive (cl : Fin n → ColLayout w) : Tm n w S P WR → Prop
  | .inl (ci, _) => ci.2 ∈ (cl ci.1).main ∨ ci.2 ∈ (cl ci.1).stage2
  | .inr _ => True

instance (cl : Fin n → ColLayout w) : DecidablePred (tmLive (S := S) (P := P) (WR := WR) cl) :=
  fun t => by
    rcases t with _ | _ <;> (unfold tmLive; infer_instance)

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R)

/-- Opening group `k` of round `j` of the reference shape. -/
abbrev opAt (j k : ℕ) : OpeningRef :=
  (refOps (S := S) (P := P) (WR := WR) pk cl pre j).getD k noRef

/-- Its opening point at `ζ = z`, in the model. -/
noncomputable abbrev ptAt (j k : ℕ) (z : Ext) : Fp3Model :=
  GoldilocksExt3.toModel ((refPts (S := S) (P := P) (WR := WR) pk cl pre z).getD
    (opAt (S := S) (P := P) (WR := WR) pk cl pre j k).pointIdx 0)

/-- **The layout names the verifier's terms of layer `h`**: every live term of the layer names a
term of the level, each term of the level is named by one live term; a column names a group of
its circuit in the trace batch (`0`) or the lookup batch (`1`) and its position among the main or
lookup columns there, at `ζ` or at `g ζ`; a slice coordinate `(s, k)` names column `3 s + k` of
its circuit's quotient matrix, at `ζ`; a mask coordinate `(p, k)` column `3 p + k` of the mask
matrix (`n` of batch `1`), at `ζ`; the randomizer the randomizer matrix (`n` of batch `2`), at
`ζ`; a column outside the main and lookup columns names a group index `≥ mo`. -/
structure LayMatch (mo : ℕ) (h : Fin (R + 1)) : Prop where
  mem : ∀ t : Tm n w S P WR, tmOn C₀ h t → tmLive cl t →
    tmAddr L t ∈ vT (refOps (S := S) (P := P) (WR := WR) pk cl pre h)
  inj : ∀ t t' : Tm n w S P WR, tmOn C₀ h t → tmOn C₀ h t' → tmLive cl t → tmLive cl t' →
    tmAddr L t = tmAddr L t' → t = t'
  surj : ∀ x ∈ vT (refOps (S := S) (P := P) (WR := WR) pk cl pre h),
    ∃ t : Tm n w S P WR, tmOn C₀ h t ∧ tmLive cl t ∧ tmAddr L t = x
  col : ∀ (c : Fin n) (i : Fin w) (b : Bool), C₀.lay c = h →
    (i ∈ (cl c).main ∨ i ∈ (cl c).stage2) →
    (opAt (S := S) (P := P) (WR := WR) pk cl pre h
        (tmAddr (WR := WR) L (.inl ((c, i), b))).1).matrix = c.val ∧
      (((opAt (S := S) (P := P) (WR := WR) pk cl pre h
          (tmAddr (WR := WR) L (.inl ((c, i), b))).1).batch = 0 ∧
        (cl c).main[(tmAddr (WR := WR) L (.inl ((c, i), b))).2]? = some i) ∨
       ((opAt (S := S) (P := P) (WR := WR) pk cl pre h
          (tmAddr (WR := WR) L (.inl ((c, i), b))).1).batch = 1 ∧
        (cl c).stage2[(tmAddr (WR := WR) L (.inl ((c, i), b))).2]? = some i)) ∧
      ∀ z, ptAt (S := S) (P := P) (WR := WR) pk cl pre h
          (tmAddr (WR := WR) L (.inl ((c, i), b))).1 z =
        if b then algebraMap GoldilocksField Fp3Model (C₀.g h) * GoldilocksExt3.toModel z
        else GoldilocksExt3.toModel z
  phantom : ∀ (c : Fin n) (i : Fin w), ¬ (i ∈ (cl c).main ∨ i ∈ (cl c).stage2) →
    mo ≤ L.oZ (c, i) ∧ mo ≤ L.oZg (c, i)
  slice : ∀ (c : Fin n) (sk : Fin S × Fin 3), C₀.lay c = h →
    (opAt (S := S) (P := P) (WR := WR) pk cl pre h (L.oS (c, sk))).batch = 2 ∧
      (opAt (S := S) (P := P) (WR := WR) pk cl pre h (L.oS (c, sk))).matrix = c.val ∧
      L.cS (c, sk) = sk.1.val * 3 + sk.2.val ∧
      ∀ z, ptAt (S := S) (P := P) (WR := WR) pk cl pre h (L.oS (c, sk)) z =
        GoldilocksExt3.toModel z
  mask : ∀ pj : Fin P × Fin 3, C₀.lm = h →
    (opAt (S := S) (P := P) (WR := WR) pk cl pre h (L.oM pj)).batch = 1 ∧
      (opAt (S := S) (P := P) (WR := WR) pk cl pre h (L.oM pj)).matrix = n ∧
      L.cM pj = pj.1.val * 3 + pj.2.val ∧
      ∀ z, ptAt (S := S) (P := P) (WR := WR) pk cl pre h (L.oM pj) z = GoldilocksExt3.toModel z
  rand : h = 0 →
    (opAt (S := S) (P := P) (WR := WR) pk cl pre h L.oR).batch = 2 ∧
      (opAt (S := S) (P := P) (WR := WR) pk cl pre h L.oR).matrix = n ∧
      ∀ z, ptAt (S := S) (P := P) (WR := WR) pk cl pre h L.oR z = GoldilocksExt3.toModel z

end Layout

/-! ## The honest columns of the first three batches -/

section Cols

variable {n w S P R WR : ℕ} (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (cls : ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR)
  (fp : ℕ → List GoldilocksField[X]) (ch : StarkChal)

theorem getD_map_of_getElem? {α : Type} {l : List α} {g : α → GoldilocksField[X]} {k : ℕ}
    {a : α} (h : l[k]? = some a) : (l.map g).getD k 0 = g a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]
  rfl

theorem colPoly3_main (c : Fin n) (col : ℕ) :
    colPoly3 C₀ numAt cl cls wt r fp ch 0 c.val col =
      (mainPolys C₀ cl (wt 0 0).1 r.1 c).getD col 0 := by
  simp [colPoly3, colPolys3, colPolys, c.isLt]

theorem colPoly3_look (c : Fin n) (col : ℕ) :
    colPoly3 C₀ numAt cl cls wt r fp ch 1 c.val col =
      (lookPolys C₀ cl (witAtE wt ch.beta ch.gamma).1 r.1 c).getD col 0 := by
  simp [colPoly3, colPolys3, colPolys, c.isLt]

theorem colPoly3_slice (c : Fin n) (col : ℕ) :
    colPoly3 C₀ numAt cl cls wt r fp ch 2 c.val col =
      (slicePolys (circCh C₀ numAt cls ⟨ch.beta, ch.gamma, ch.alpha, 0⟩)
        (witAtE wt ch.beta ch.gamma).1 (witAtE wt ch.beta ch.gamma).2 r.1 c).getD col 0 := by
  simp [colPoly3, colPolys3, colPolys, c.isLt]

theorem colPoly3_mask (col : ℕ) :
    colPoly3 C₀ numAt cl cls wt r fp ch 1 n col = (maskPolys C₀ r.1).getD col 0 := by
  simp [colPoly3, colPolys3, colPolys]

theorem colPoly3_rand (col : ℕ) :
    colPoly3 C₀ numAt cl cls wt r fp ch 2 n col = (randPolys C₀ r.2).getD col 0 := by
  simp [colPoly3, colPolys3, colPolys]

end Cols

/-! ## The match of a layer -/

section Match

variable {n w S P R WR kOpen mw mo nR : ℕ}

theorem weight_zero_of_mo_le {q lg : ℕ} (x : Rec kOpen mw mo nR q lg) {o : ℕ} (col : ℕ)
    (ho : mo ≤ o) : x.weight o col = 0 := by
  unfold Rec.weight
  simp [show ¬ o < mo by omega]

theorem weight_toRec' (cls : ByteZk.Claims) (c : RunChal) {q lg o col : ℕ} (ho : o < mo)
    (hc : col < mw) :
    (toRec kOpen mw mo nR q lg cls c).weight o col =
      DecodeZk.decWeight (tcOf c.sched) o col := by
  simp only [Rec.weight, ho, hc, ↓reduceDIte, toRec, DecodeZk.decWeight, tcOf,
    GoldilocksExt3.toModel_mul]

/-- The roll-ins of the model at layer `h`: level `h`, plus the randomizer at `h = 0`. -/
theorem rollAt_topOf (pub : SinglePublic) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (L : DecodeZk.Layout n w S P R) (wt : WitBG n w P) (r : Rand C₀ WR)
    (x : Rec kOpen mw mo nR pub.sys.fri.numQueries (pubLogMaxHeight pub)) (h : Fin (R + 1)) :
    rollAt (topOf pub C₀ numAt L wt r x).2 (topOf pub C₀ numAt L wt r x).1 h.val =
      realW (circOf C₀ (numOfRec numAt) x) (decOf (WR := WR) C₀ numAt L x) (wt x.beta x.gamma).1
          (wt x.beta x.gamma).2 r.1 h +
        if h = 0 then rDeep (decOf (WR := WR) C₀ numAt L x).ζ (decOf (WR := WR) C₀ numAt L x).cR
          r.2 else 0 := by
  unfold rollAt topOf
  by_cases hh : h = 0
  · subst hh
    simp
  · have hv : h.val ≠ 0 := fun e => hh (Fin.ext e)
    have e : ∀ k : Fin R, k.val + 1 = h.val → k.succ = h := fun k hk => Fin.ext (by simp [hk])
    rw [ite_eq_right hv, dite_eq_left (by omega), ite_eq_right hh, add_zero]
    dsimp only
    exact congrArg (fun k => realW (circOf C₀ (numOfRec numAt) x) (decOf (WR := WR) C₀ numAt L x)
      (wt x.beta x.gamma).1 (wt x.beta x.gamma).2 r.1 k) (e ⟨h.val - 1, by omega⟩ (by simp; omega))

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (fp : ℕ → List GoldilocksField[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal)

/-- **The match of layer `h`**: the part of the first three batches of the level polynomial of
round `h`, at the reference groups and points, is level `h` of the model. -/
theorem levelW_layer (hmain : MainFixed cl wt)
    (hcov : ZkFixedLevels.coverB (· != 3) pk.pub.sys.fri.logBlowup (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub) (refShape (S := S) (P := P) (WR := WR) pk cl pre) mw mo = true)
    (h : Fin (R + 1)) (hj : h.val ≤ (pubSchedule pk.pub).length)
    (hlay : LayMatch (WR := WR) pk C₀ cl pre L mo h) :
    lvlPolyIf (· ≠ 3) (colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark) c.sched
        (refPts (S := S) (P := P) (WR := WR) pk cl pre c.stark.zeta)
        (refOps (S := S) (P := P) (WR := WR) pk cl pre h) =
      rollAt (topOf pk.pub C₀ numAt L wt r
          (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).2
        (topOf pk.pub C₀ numAt L wt r
          (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).1
        h.val := by
  set x := toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c with hx
  rw [rollAt_topOf]
  unfold realW
  rw [rDeep_eq_sum, witW_add_eq (Rp := fun i => polyOfFin (r.2 i)),
    lvlPolyIf_ne3_eq]
  symm
  refine sum_reindex _ _ _ (tmAddr L) (fun t => tmOn C₀ h t ∧ tmLive cl t) ?_
    (fun t ht => hlay.mem t ht.1 ht.2)
    (fun t t' ht ht' => hlay.inj t t' ht.1 ht'.1 ht.2 ht'.2)
    (fun y hy => by
      obtain ⟨t, h1, h2, h3⟩ := hlay.surj y hy
      exact ⟨t, ⟨h1, h2⟩, h3⟩) ?_
  · rintro t ht
    unfold tmVal
    split_ifs with hon
    · rcases t with ⟨⟨cc, i⟩, b⟩ | _
      · have hph := hlay.phantom cc i (fun hl => ht ⟨hon, hl⟩)
        cases b
        · show C (x.weight _ _) * _ = 0
          rw [weight_zero_of_mo_le x _ hph.1, map_zero, zero_mul]
        · show C (x.weight _ _) * _ = 0
          rw [weight_zero_of_mo_le x _ hph.2, map_zero, zero_mul]
      · exact absurd ⟨hon, trivial⟩ ht
    · rfl
  · rintro t ⟨hon, hlive⟩
    have hT := hlay.mem t hon hlive
    simp only [vT, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hT
    obtain ⟨⟨hk, hb3⟩, hcol⟩ := hT
    obtain ⟨hmo, hmw⟩ := cover_of_coverB hcov hj (mem_zipIdx_getD hk)
      (by simpa using hb3)
    have hw : x.weight (tmAddr (WR := WR) L t).1 (tmAddr (WR := WR) L t).2 =
        DecodeZk.decWeight (tcOf c.sched) (tmAddr (WR := WR) L t).1 (tmAddr (WR := WR) L t).2 :=
      weight_toRec' _ _ hmo (lt_of_lt_of_le hcol hmw)
    unfold tmVal
    split_ifs with hon'
    swap
    · exact absurd hon hon'
    rcases t with ⟨⟨cc, i⟩, b⟩ | ⟨cc, sk⟩ | pj | i
    · obtain ⟨hmat, hbat, hpt⟩ := hlay.col cc i b hon hlive
      simp only [opAt, ptAt] at hmat hbat hpt
      have hpoly : colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark
          ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD
            (tmAddr (WR := WR) L (.inl ((cc, i), b))).1 noRef).batch
          ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD
            (tmAddr (WR := WR) L (.inl ((cc, i), b))).1 noRef).matrix
          (tmAddr (WR := WR) L (.inl ((cc, i), b))).2 =
          xCols C₀ (wt x.beta x.gamma).1 r.1 cc i := by
        rw [hmat]
        rcases hbat with ⟨hb, hm⟩ | ⟨hb, hm⟩
        · rw [hb, colPoly3_main, mainPolys, getD_map_of_getElem? hm]
          simp only [xCols, cols]
          rw [hmain x.beta x.gamma cc i (List.mem_of_getElem? hm)]
        · rw [hb, colPoly3_look, lookPolys, getD_map_of_getElem? hm]
          rfl
      rw [hpoly, hpt c.stark.zeta, ← hw]
      cases b
      · rfl
      · rfl
    · obtain ⟨hb, hmat, hcS, hpt⟩ := hlay.slice cc sk hon
      simp only [opAt, ptAt] at hb hmat hpt
      simp only [tmAddr] at hw ⊢
      have hpoly : colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark
          ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD (L.oS (cc, sk)) noRef).batch
          ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD (L.oS (cc, sk)) noRef).matrix
          (L.cS (cc, sk)) =
          xSlices (circOf C₀ (numOfRec numAt) x) (wt x.beta x.gamma).1 (wt x.beta x.gamma).2
            r.1 cc sk := by
        rw [hb, hmat, colPoly3_slice, hcS]
        simp only [slicePolys]
        rw [getD_flat3]
        rfl
      rw [hpoly, hpt c.stark.zeta, ← hw]
      rfl
    · obtain ⟨hb, hmat, hcM, hpt⟩ := hlay.mask pj hon
      simp only [opAt, ptAt] at hb hmat hpt
      simp only [tmAddr] at hw ⊢
      have hpoly : colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark
          ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD (L.oM pj) noRef).batch
          ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD (L.oM pj) noRef).matrix
          (L.cM pj) = xMasks (C := C₀) r.1 pj.1 pj.2 := by
        rw [hb, hmat, colPoly3_mask, hcM, maskPolys, getD_flat3]
      rw [hpoly, hpt c.stark.zeta, ← hw]
      rfl
    · obtain ⟨hb, hmat, hpt⟩ := hlay.rand hon
      simp only [opAt, ptAt] at hb hmat hpt
      simp only [tmAddr] at hw ⊢
      have hpoly : colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark
          ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD L.oR noRef).batch
          ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD L.oR noRef).matrix
          i.val = polyOfFin (r.2 i) := by
        rw [hb, hmat, colPoly3_rand, randPolys,
          getD_map_of_getElem? (by simp : (List.finRange WR)[i.val]? = some i)]
      rw [hpoly, hpt c.stark.zeta, ← hw]
      rfl

end Match

/-! ## Nothing of the first three batches past the last layer -/

section Past

variable {n w S P R WR kOpen mw mo nR : ℕ} (pk : ProvingKey) (cl : Fin n → ColLayout w)
  (pre : StarkChal → Array (Array (Array Ext)))

/-- **No term of the first three batches past round `rOf pk`**, from the layers at rounds and
`inAtLayersB`. -/
theorem noInputPast (hB : layersAtRoundsB pk.pub = true)
    (hin : ZkInputLevels.inAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hr : 1 ≤ (pubSchedule pk.pub).length) (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) {j : ℕ}
    (hj : j ≤ (pubSchedule pk.pub).length) (hRj : rOf pk < j) {y : Σ _ : ℕ, ℕ}
    (hy : y ∈ vT (refOps (S := S) (P := P) (WR := WR) pk cl pre j)) : False := by
  simp only [vT, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hy
  obtain ⟨⟨hk, hb⟩, -⟩ := hy
  obtain ⟨⟨d, hd, hod⟩, hlev⟩ := mem_refOps pk cl pre (getD_mem hk)
  have hbl : ((refOps (S := S) (P := P) (WR := WR) pk cl pre j).getD y.1 noRef).batch <
      (pubLogDegrees pk.pub).length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by omega)] at hd
    simp at hd
  have hin' : (List.range (pubLogDegrees pk.pub).length).all (fun b =>
      b == 3 || ((pubLogDegrees pk.pub).getD b []).all fun d =>
        (pubLayers pk.pub).any fun l => l + 1 == d) = true := hin
  have h1 := List.all_eq_true.mp hin' _ (List.mem_range.mpr hbl)
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h3 | hall
  · exact hb h3
  obtain ⟨l, hl, hld⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall d hd)
  rw [beq_iff_eq] at hld
  have := le_rOf_of_layer pk hB hr hpos hj hlev hl (by omega)
  omega

theorem fixWithin_mono {R' : ℕ} (h : FixWithin (S := S) (P := P) (WR := WR) pk cl pre R')
    (hR : R' ≤ R) : FixWithin (S := S) (P := P) (WR := WR) pk cl pre R :=
  fun j hj hRj => h j hj (by omega)

end Past

/-! ## The level match -/

section Level

variable {n w S P R WR kOpen mw mo nR : ℕ}
  (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (fp : ℕ → List GoldilocksField[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal)

/-- **The hypothesis `hw` of `levelMatch3_of`**: from the layout of the terms of every layer
(`LayMatch`), main columns that do not read the lookup challenges, the weights of the first three
batches in the record (`coverB`), the layers at rounds and `inAtLayersB`, for `R ≥ rOf pk`. -/
theorem levelW_of (hpre : PreFixed pre) (hmain : MainFixed cl wt)
    (hcov : ZkFixedLevels.coverB (· != 3) pk.pub.sys.fri.logBlowup (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub) (refShape (S := S) (P := P) (WR := WR) pk cl pre) mw mo = true)
    (hlay : ∀ h : Fin (R + 1), LayMatch (WR := WR) pk C₀ cl pre L mo h)
    (hB : layersAtRoundsB pk.pub = true)
    (hin : ZkInputLevels.inAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hr : 1 ≤ (pubSchedule pk.pub).length) (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a)
    (hRr : rOf pk ≤ R) :
    ∀ j ≤ (pubSchedule pk.pub).length,
      lvlPolyIf (· ≠ 3) (colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark) c.sched
          (claimPoints (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c))
          (hops pk C₀ numAt cl pre claimsOf wt r c j) =
        rollAt (topOf pk.pub C₀ numAt L wt r
            (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).2
          (topOf pk.pub C₀ numAt L wt r
            (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).1 j := by
  intro j hj
  unfold hops
  rw [claimShape_hcls_ref pk C₀ numAt cl pre claimsOf wt r c hpre,
    claimPoints_hcls_ref pk C₀ numAt cl pre claimsOf wt r c hpre]
  by_cases hjR : j ≤ R
  · exact levelW_layer pk C₀ numAt cl pre L fp claimsOf wt r c hmain hcov ⟨j, by omega⟩ hj
      (hlay _)
  · rw [lvlPolyIf_ne3_eq, Finset.sum_eq_zero fun y hy =>
      (noInputPast pk cl pre hB hin hr hpos hj (by omega) hy).elim]
    unfold rollAt
    rw [ite_eq_right (show j ≠ 0 by omega), dite_eq_right (show ¬ j - 1 < R by omega)]

/-- **`LevelMatch3` for the public addition `fixDeep`**: `hw` from `levelW_of`, `hf` from
`fixMatch` with `FixCover` from `fixCoverB` and `FixWithin` from `fixAtLayersB`. -/
theorem levelMatch3_fixDeep (hpre : PreFixed pre) (hmain : MainFixed cl wt)
    (hcov : ZkFixedLevels.coverB (· != 3) pk.pub.sys.fri.logBlowup (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub) (refShape (S := S) (P := P) (WR := WR) pk cl pre) mw mo = true)
    (hfcov : ZkFixedLevels.fixCoverB pk.pub.sys.fri.logBlowup (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub) (refShape (S := S) (P := P) (WR := WR) pk cl pre) mw mo = true)
    (hlay : ∀ h : Fin (R + 1), LayMatch (WR := WR) pk C₀ cl pre L mo h)
    (hB : layersAtRoundsB pk.pub = true)
    (hin : ZkInputLevels.inAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hfl : ZkFixedLevels.fixAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hr : 1 ≤ (pubSchedule pk.pub).length) (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a)
    (hRr : rOf pk ≤ R) :
    LevelMatch3 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L
      (fixDeep (S := S) (P := P) (WR := WR) pk cl pre fp) fp claimsOf wt r c :=
  levelMatch3_of pk C₀ numAt cl pre L _ fp claimsOf wt r c
    (levelW_of pk C₀ numAt cl pre L fp claimsOf wt r c hpre hmain hcov hlay hB hin hr hpos hRr)
    (fixMatch pk C₀ numAt cl pre fp claimsOf wt r c hpre (fixCover_of pk cl pre hfcov)
      (fixWithin_mono pk cl pre (fixWithin_of pk cl pre hB hfl hr hpos) hRr))

end Level

end Cryptix.CertiFRI.Zk.WholeProof
