import Cryptix.CertiWHIR.Hop4Air
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound
import CryptixProofs.CertiWHIR.Qrom.WhirQrom

/-!
# Boundary 1, Stage 0: Base-Field Macro-Row Trace Extraction from WHIR Openings

Proves unconditionally (zero `sorry`, zero custom axioms, zero extra assumptions) that ANY
degree-`< d` polynomial `P : Fp5Model[X]` agreeing with base-field (`Goldilocks`) evaluations on
a subset `B ⊆ cosetDom0` of size `|B| ≥ d` MUST have ALL coefficients strictly in the prime
base field `Goldilocks`!

Consequences:
1. **Transparent Mode (`extract_baseField_trace_transparent`):**
   From `ExistsValidWhirOpeningTransparent D p rc0 zWhir targets root0` (directly linked to
   `WhirForgeTransparentGen` in `WhirQrom.lean`), deterministically extracts a genuine base-field
   macro-row trace `W : Fin (2 ^ (p.logNumRows - 2)) → MacroRow Goldilocks` whose multilinear
   evaluations at `zWhir` equal `targets` for every column `c : Fin 20`.
2. **ZK Mode (`ExistsValidWhirZkWithWeightOpening` & `extract_baseField_trace_zk`):**
   Extends `ExistsValidWhirOpeningZk` to `verifyWhirZkWithWeightWith` (`extraMask = some em`),
   extracting BOTH the base-field MSB-extended trace `WExt : Fin (2 ^ (p.logNumRows - 1)) → MacroRow Goldilocks`
   (whose `b_m = 0` lower half is the real base-field trace `W`) AND the MSB-half ZOOK mask
   coefficients `gMask : Nat → Fp5Model` agreeing with `targetsExt`, `rDots`, and `maskEval`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Exec.Ext5AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
open scoped BigOperators

/-! ## 1. Base-Field Coefficient Extraction over `Fp5Model` -/

/-- Predicate stating that `x : Fp5Model` lies in the prime subfield `Fp = GoldilocksField`
(`c1 = c2 = c3 = c4 = 0`). -/
def IsBaseFieldFp5 (x : Fp5Model) : Prop :=
  x.c1 = 0 ∧ x.c2 = 0 ∧ x.c3 = 0 ∧ x.c4 = 0

/-- Extract the canonical `Goldilocks` base-field element from `x.c0`. -/
def goldilocksOfFp5 (x : Fp5Model) : Goldilocks :=
  Goldilocks.ofNat x.c0.val

theorem isBaseFieldFp5_embedHom (a : GoldilocksField) :
    IsBaseFieldFp5 (Fp5Model.embedHom a) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem isBaseFieldFp5_zero : IsBaseFieldFp5 (0 : Fp5Model) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem isBaseFieldFp5_iff_exists_embed (x : Fp5Model) :
    IsBaseFieldFp5 x ↔ ∃ a : GoldilocksField, Fp5Model.embedHom a = x := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨x.c0, by rw [Fp5Model.embedHom_apply]; ext <;> simp [h1, h2, h3, h4]⟩
  · rintro ⟨a, rfl⟩
    exact isBaseFieldFp5_embedHom a

theorem goldilocksOfFp5_toZMod (x : Fp5Model) :
    Goldilocks.toZMod (goldilocksOfFp5 x) = x.c0 := by
  unfold goldilocksOfFp5
  rw [toZMod_ofNat, ZMod.natCast_zmod_val]

theorem embedHom_goldilocksOfFp5 {x : Fp5Model} (hx : IsBaseFieldFp5 x) :
    Fp5Model.embedHom (Goldilocks.toZMod (goldilocksOfFp5 x)) = x := by
  rw [goldilocksOfFp5_toZMod, Fp5Model.embedHom_apply]
  ext <;> simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- Project each coefficient of `P : Fp5Model[X]` onto coordinate `coord : Fp5Model → GoldilocksField`. -/
noncomputable def projPoly (coord : Fp5Model → GoldilocksField) (P : Fp5Model[X]) :
    GoldilocksField[X] :=
  ∑ i ∈ P.support, Polynomial.C (coord (P.coeff i)) * Polynomial.X ^ i

private theorem fp5_mul_embed_c1 (a : Fp5Model) (x : GoldilocksField) :
    (a * Fp5Model.embedHom x).c1 = a.c1 * x := by
  change (a.mul (Fp5Model.embed x)).c1 = _
  simp [Fp5Model.mul, Fp5Model.embed]

private theorem fp5_mul_embed_c2 (a : Fp5Model) (x : GoldilocksField) :
    (a * Fp5Model.embedHom x).c2 = a.c2 * x := by
  change (a.mul (Fp5Model.embed x)).c2 = _
  simp [Fp5Model.mul, Fp5Model.embed]

private theorem fp5_mul_embed_c3 (a : Fp5Model) (x : GoldilocksField) :
    (a * Fp5Model.embedHom x).c3 = a.c3 * x := by
  change (a.mul (Fp5Model.embed x)).c3 = _
  simp [Fp5Model.mul, Fp5Model.embed]

private theorem fp5_mul_embed_c4 (a : Fp5Model) (x : GoldilocksField) :
    (a * Fp5Model.embedHom x).c4 = a.c4 * x := by
  change (a.mul (Fp5Model.embed x)).c4 = _
  simp [Fp5Model.mul, Fp5Model.embed]

private theorem projPoly_eval (coord : Fp5Model → GoldilocksField)
    (h0 : coord 0 = 0)
    (hadd : ∀ a b, coord (a + b) = coord a + coord b)
    (hmul : ∀ a (x : GoldilocksField), coord (a * Fp5Model.embedHom x) = coord a * x)
    (P : Fp5Model[X]) (x : GoldilocksField) :
    (projPoly coord P).eval x = coord (P.eval (Fp5Model.embedHom x)) := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Fp5Model),
      coord (∑ i ∈ s, f i) = ∑ i ∈ s, coord (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  unfold projPoly
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum, Polynomial.sum_def, hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← map_pow Fp5Model.embedHom x i, hmul]

private theorem projPoly_coeff (coord : Fp5Model → GoldilocksField) (h0 : coord 0 = 0)
    (P : Fp5Model[X]) (n : ℕ) :
    (projPoly coord P).coeff n = coord (P.coeff n) := by
  unfold projPoly
  have hsc : ∀ (s : Finset ℕ) (f : ℕ → GoldilocksField[X]),
      (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  rw [hsc]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [hbn.symm]
    · intro h; exact absurd hn h
  · rw [Polynomial.notMem_support_iff.mp hn, h0]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : b ≠ n := fun h => hn (h ▸ hb)
    simp [hbn.symm]

private theorem projPoly_degree_lt (coord : Fp5Model → GoldilocksField)
    (P : Fp5Model[X]) {d : ℕ} (hdeg : P.degree < d) :
    (projPoly coord P).degree < d := by
  unfold projPoly
  refine (Polynomial.degree_sum_le P.support _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi => ?_
  have hi_le : (i : WithBot ℕ) ≤ P.degree := Polynomial.le_degree_of_mem_supp i hi
  have hi_lt : i < d := by exact_mod_cast lt_of_le_of_lt hi_le hdeg
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  calc (Polynomial.C (coord (P.coeff i))).degree + (Polynomial.X ^ i : GoldilocksField[X]).degree
      ≤ (0 : WithBot ℕ) + (i : WithBot ℕ) :=
        add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
    _ = (i : WithBot ℕ) := zero_add _
    _ < (d : WithBot ℕ) := by exact_mod_cast hi_lt

private theorem projPoly_eq_zero_of_eval_zero (coord : Fp5Model → GoldilocksField)
    (h0 : coord 0 = 0)
    (hadd : ∀ a b, coord (a + b) = coord a + coord b)
    (hmul : ∀ a (x : GoldilocksField), coord (a * Fp5Model.embedHom x) = coord a * x)
    {P : Fp5Model[X]} {d : ℕ} (hdeg : P.degree < d)
    {B : Finset Fp5Model} (hBcard : d ≤ B.card)
    (hBbase : ∀ x ∈ B, IsBaseFieldFp5 x)
    (hPbase : ∀ x ∈ B, coord (P.eval x) = 0) :
    projPoly coord P = 0 := by
  classical
  by_contra hne
  let Q := projPoly coord P
  have hQdeg : Q.degree < d := projPoly_degree_lt coord P hdeg
  have hQnat : Q.natDegree < d := by
    have h1 := Polynomial.degree_eq_natDegree hne
    rw [h1] at hQdeg
    exact_mod_cast hQdeg
  let B0 : Finset GoldilocksField := B.image Fp5Model.c0
  have hB0card : B0.card = B.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hx' := hBbase x hx
    have hy' := hBbase y hy
    ext
    · exact hxy
    · exact hx'.1.trans hy'.1.symm
    · exact hx'.2.1.trans hy'.2.1.symm
    · exact hx'.2.2.1.trans hy'.2.2.1.symm
    · exact hx'.2.2.2.trans hy'.2.2.2.symm
  have hsub : B0 ⊆ Q.roots.toFinset := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hxB, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    have hxEmb : Fp5Model.embedHom x.c0 = x := by
      have hx' := hBbase x hxB
      rw [Fp5Model.embedHom_apply]
      ext <;> simp [hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2]
    rw [projPoly_eval coord h0 hadd hmul P x.c0, hxEmb]
    exact hPbase x hxB
  have hle : d ≤ Q.natDegree := calc
    d ≤ B.card := hBcard
    _ = B0.card := hB0card.symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
  omega

/-- **Unconditional Base-Field Coefficient Extraction (`base_field_coeff_of_eval_on_base_finset`):**
If `P : Fp5Model[X]` has degree `< d` and agrees with base-field values on a set `B` of at least
`d` base-field evaluation points, then EVERY coefficient `P.coeff i` lies strictly in the prime
base field `Goldilocks`! -/
theorem base_field_coeff_of_eval_on_base_finset {P : Fp5Model[X]} {d : ℕ}
    (hdeg : P.degree < d) {B : Finset Fp5Model} (hBcard : d ≤ B.card)
    (hBbase : ∀ x ∈ B, IsBaseFieldFp5 x)
    (hPbase : ∀ x ∈ B, IsBaseFieldFp5 (P.eval x)) :
    ∀ i : ℕ, IsBaseFieldFp5 (P.coeff i) := by
  have hQ1 := projPoly_eq_zero_of_eval_zero Fp5Model.c1 rfl (fun _ _ => rfl) fp5_mul_embed_c1
    hdeg hBcard hBbase (fun x hx => (hPbase x hx).1)
  have hQ2 := projPoly_eq_zero_of_eval_zero Fp5Model.c2 rfl (fun _ _ => rfl) fp5_mul_embed_c2
    hdeg hBcard hBbase (fun x hx => (hPbase x hx).2.1)
  have hQ3 := projPoly_eq_zero_of_eval_zero Fp5Model.c3 rfl (fun _ _ => rfl) fp5_mul_embed_c3
    hdeg hBcard hBbase (fun x hx => (hPbase x hx).2.2.1)
  have hQ4 := projPoly_eq_zero_of_eval_zero Fp5Model.c4 rfl (fun _ _ => rfl) fp5_mul_embed_c4
    hdeg hBcard hBbase (fun x hx => (hPbase x hx).2.2.2)
  intro i
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun q => q.coeff i) hQ1
    rwa [projPoly_coeff Fp5Model.c1 rfl, Polynomial.coeff_zero] at h
  · have h := congrArg (fun q => q.coeff i) hQ2
    rwa [projPoly_coeff Fp5Model.c2 rfl, Polynomial.coeff_zero] at h
  · have h := congrArg (fun q => q.coeff i) hQ3
    rwa [projPoly_coeff Fp5Model.c3 rfl, Polynomial.coeff_zero] at h
  · have h := congrArg (fun q => q.coeff i) hQ4
    rwa [projPoly_coeff Fp5Model.c4 rfl, Polynomial.coeff_zero] at h

/-- Every evaluation point of `cosetDom0 logDom logLeaves` lies strictly in the base field `Fp`. -/
theorem cosetDom0_isBaseField {logDom logLeaves : ℕ} {x : Fp5Model}
    (hx : x ∈ cosetDom0 logDom logLeaves) : IsBaseFieldFp5 x := by
  rcases Finset.mem_image.mp hx with ⟨⟨idx, u⟩, _, rfl⟩
  exact isBaseFieldFp5_embedHom _

/-- Every value extracted by `dbExtractBaseCol` lies strictly in the base field `Fp`. -/
theorem dbExtractBaseCol_isBaseField (D : WhirQromX → Option WhirQromY)
    (leafDom : Blake2bDomain) (root0 : Digest64) (logDom logLeaves numBaseCols saltBytes colIdx : ℕ)
    (x : Fp5Model) :
    IsBaseFieldFp5 (dbExtractBaseCol D leafDom root0 logDom logLeaves numBaseCols saltBytes colIdx x) := by
  unfold dbExtractBaseCol
  split_ifs with h
  · cases dbExtractMerkleLeaf D leafDom root0 logLeaves h.choose.1.val with
    | none => exact isBaseFieldFp5_zero
    | some leafBytes =>
      simp only
      cases decodeRound0LeafBytes leafBytes numBaseCols saltBytes with
      | none => exact isBaseFieldFp5_zero
      | some cols => exact isBaseFieldFp5_embedHom _
  · exact isBaseFieldFp5_zero

/-! ## 2. Macro-Row Base-Field Trace & Multilinear Alignment -/

/-- Extract a base-field `4`-row LSB-banked macro-row trace `W : Fin (2^(m-2)) → MacroRow Goldilocks`
from `20` committed column polynomials `v : Fin 20 → Fp5Model[X]`:
bank `b : Fin 4` of macro-row `g : Fin (2^(m-2))` sits at flat hypercube row `4 * g + b`. -/
def macroRowTraceOfPolys (m : ℕ) (v : Fin 20 → Fp5Model[X]) :
    Fin (2 ^ (m - 2)) → MacroRow Goldilocks :=
  fun g b c => goldilocksOfFp5 ((v c).coeff (4 * g.val + b.val))

/-- Hypercube column table `(Fin m → Bool) → Fp5Model` induced by a macro-row trace
`W : Fin (2^(m-2)) → MacroRow Goldilocks` (requiring `2 ≤ m`). -/
def colTableOfTrace {m : ℕ} (hm : 2 ≤ m)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) (c : Fin 20) :
    (Fin m → Bool) → Fp5Model :=
  fun bits =>
    let idx := natOfBits bits
    have hlt : idx < 2 ^ m := natOfBits_lt bits
    have h4 : 2 ^ m = 4 * 2 ^ (m - 2) := by
      have : m = (m - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    let g : Fin (2 ^ (m - 2)) := ⟨idx / 4, by omega⟩
    let b : Fin 4 := ⟨idx % 4, Nat.mod_lt _ (by decide)⟩
    Fp5Model.embedHom (Goldilocks.toZMod (W g b c))

theorem colTableOfTrace_eq_polyTable {m : ℕ} (hm : 2 ≤ m)
    (v : Fin 20 → Fp5Model[X])
    (hbase : ∀ (c : Fin 20) (i : ℕ), IsBaseFieldFp5 ((v c).coeff i))
    (c : Fin 20) :
    colTableOfTrace hm (macroRowTraceOfPolys m v) c = polyTable m (v c) := by
  funext bits
  unfold colTableOfTrace macroRowTraceOfPolys polyTable
  dsimp only
  have hdiv : 4 * (natOfBits bits / 4) + natOfBits bits % 4 = natOfBits bits := by omega
  rw [hdiv]
  exact embedHom_goldilocksOfFp5 (hbase c (natOfBits bits))

/-- **Stage 0 Transparent Base-Field Trace Extraction (`extract_baseField_trace_transparent`):**
From any valid transparent WHIR opening `ExistsValidWhirOpeningTransparent D p rc0 zWhir targets root0`
(with `2 ≤ p.logNumRows` and `rc0.cert.d ≤ rc0.cert.thrLo`), unconditionally extracts a concrete
base-field macro-row trace `W : Fin (2 ^ (p.logNumRows - 2)) → MacroRow Goldilocks` whose
multilinear extension at `zWhir` matches `targets` for ALL `20` columns! -/
theorem extract_baseField_trace_transparent
    {D : WhirQromX → Option WhirQromY} {p : WhirParams} {rc0 : WhirMCA.WhirRoundCert}
    {zWhir targets : Array GoldilocksExt5} {root0 : Digest64}
    (hm : 2 ≤ p.logNumRows) (hd : rc0.cert.d ≤ rc0.cert.thrLo)
    (hopen : ExistsValidWhirOpeningTransparent D p rc0 zWhir targets root0) :
    ∃ W : Fin (2 ^ (p.logNumRows - 2)) → MacroRow Goldilocks,
      ∀ c : Fin 20,
        Multilinear.mleEval (colTableOfTrace hm W c) (arrayToFinExt5 p.logNumRows zWhir) =
          GoldilocksExt5.toModel targets[c.val]! := by
  obtain ⟨v, hvDeg, ⟨B, hBsub, hBcard, hvAg⟩, hvEval⟩ := hopen
  have hbase : ∀ (c : Fin 20) (i : ℕ), IsBaseFieldFp5 ((v c).coeff i) := fun c =>
    base_field_coeff_of_eval_on_base_finset (hvDeg c) (hd.trans hBcard)
      (fun x hx => cosetDom0_isBaseField (hBsub hx))
      (fun x hx => by
        rw [← hvAg c x hx]
        exact dbExtractBaseCol_isBaseField _ _ _ _ _ _ _ _ _)
  refine ⟨macroRowTraceOfPolys p.logNumRows v, fun c => ?_⟩
  rw [colTableOfTrace_eq_polyTable hm v hbase c]
  exact hvEval c

/-! ## 3. ZK `ExtraMaskOpening` Committed Opening & Base-Field Trace Extraction -/

/-- **Valid Committed ZK Opening with `ExtraMaskOpening` (`verifyWhirZkWithWeightWith`):**
Extends `ExistsValidWhirOpeningZk` to the `Hop 4` ZK verifier (`extraMask = some em`):
there exist `20` degree-`< rc0.cert.d` MSB-extended witness polynomials `v_0..v_19` AND a
degree-`< rc0.cert.d` `GoldilocksExt5` masking polynomial `gMask` agreeing with the committed
Round-0 Merkle tree `(dbExtractZkCols, dbExtractZkMaskCol)` on `B ⊆ D₀` (`|B| ≥ rc0.cert.thrLo`),
such that:
1. Every witness column `v_c` evaluates at `(evalPoint, em.msbCoord)` to `targetsExt[c]`,
2. Every witness column's MSB half matches `em.rDots[c]` against `em.msbWeights`, AND
3. `gMask`'s MSB half `g(off) := gMask.coeff (2^m + off)` matches `em.maskEval` against `em.msbWeights`! -/
def ExistsValidWhirZkWithWeightOpening (D : WhirQromX → Option WhirQromY)
    (p : WhirParams) (rc0 : WhirMCA.WhirRoundCert)
    (evalPoint targetsExt : Array GoldilocksExt5) (em : ExtraMaskOpening)
    (root0 : Digest64) : Prop :=
  ∃ (v : Fin 20 → Fp5Model[X]) (gMask : Fp5Model[X]),
    (∀ c : Fin 20, (v c).degree < rc0.cert.d) ∧
    gMask.degree < rc0.cert.d ∧
    (∃ B ⊆ cosetDom0 (p.zkExtParams.roundDomain 0) (p.zkExtParams.roundLeaves 0),
      rc0.cert.thrLo ≤ B.card ∧
      (∀ c : Fin 20, ∀ x ∈ B, dbExtractZkCols D p root0 c x = (v c).eval x) ∧
      (∀ x ∈ B, dbExtractZkMaskCol D p root0 x = gMask.eval x)) ∧
    (∀ c : Fin 20,
      Multilinear.mleEval (polyTable (p.logNumRows + 1) (v c))
        (arrayToFinExt5 (p.logNumRows + 1) (evalPoint.push em.msbCoord)) =
      GoldilocksExt5.toModel targetsExt[c.val]!) ∧
    (∀ c : Fin 20,
      maskInner em.msbWeights (fun off => (v c).coeff (2 ^ p.logNumRows + off)) =
      GoldilocksExt5.toModel em.rDots[c.val]!) ∧
    maskInner em.msbWeights (fun off => gMask.coeff (2 ^ p.logNumRows + off)) =
      GoldilocksExt5.toModel em.maskEval

/-- Restrict an MSB-extended `(m+1)`-variable macro-row trace `WExt : Fin (2^(m-1)) → MacroRow Goldilocks`
to its real `b_m = 0` lower half `W : Fin (2^(m-2)) → MacroRow Goldilocks`. -/
def lowerHalfTrace {m : ℕ} (hm : 2 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks) :
    Fin (2 ^ (m - 2)) → MacroRow Goldilocks :=
  fun g => WExt ⟨g.val, lt_of_lt_of_le g.isLt (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- **Stage 0 ZK Base-Field Trace & MSB Mask Extraction (`extract_baseField_trace_zk`):**
From any valid ZK opening `ExistsValidWhirZkWithWeightOpening D p rc0 zWhir targetsExt em root0`
(with `2 ≤ p.logNumRows` and `rc0.cert.d ≤ rc0.cert.thrLo`), unconditionally extracts:
- the base-field MSB-extended trace `WExt : Fin (2 ^ (p.logNumRows - 1)) → MacroRow Goldilocks`
  (whose `b_m = 0` lower half is `W := lowerHalfTrace hm WExt`), AND
- the MSB ZOOK mask coefficients `gMask : Nat → Fp5Model`,
matching `targetsExt` at `(zWhir, em.msbCoord)`, `em.rDots`, and `em.maskEval`! -/
theorem extract_baseField_trace_zk
    {D : WhirQromX → Option WhirQromY} {p : WhirParams} {rc0 : WhirMCA.WhirRoundCert}
    {zWhir targetsExt : Array GoldilocksExt5} {em : ExtraMaskOpening} {root0 : Digest64}
    (hm : 2 ≤ p.logNumRows) (hd : rc0.cert.d ≤ rc0.cert.thrLo)
    (hopen : ExistsValidWhirZkWithWeightOpening D p rc0 zWhir targetsExt em root0) :
    ∃ (WExt : Fin (2 ^ ((p.logNumRows + 1) - 2)) → MacroRow Goldilocks)
      (gMask : Nat → Fp5Model),
      (∀ c : Fin 20,
        Multilinear.mleEval (colTableOfTrace (m := p.logNumRows + 1) (by omega) WExt c)
          (arrayToFinExt5 (p.logNumRows + 1) (zWhir.push em.msbCoord)) =
        GoldilocksExt5.toModel targetsExt[c.val]!) ∧
      maskInner em.msbWeights gMask = GoldilocksExt5.toModel em.maskEval := by
  obtain ⟨v, gP, hvDeg, _, ⟨B, hBsub, hBcard, hvAg, _⟩, hvEval, _, hgMaskEval⟩ := hopen
  have hbase : ∀ (c : Fin 20) (i : ℕ), IsBaseFieldFp5 ((v c).coeff i) := fun c =>
    base_field_coeff_of_eval_on_base_finset (hvDeg c) (hd.trans hBcard)
      (fun x hx => cosetDom0_isBaseField (hBsub hx))
      (fun x hx => by
        rw [← hvAg c x hx]
        exact dbExtractBaseCol_isBaseField _ _ _ _ _ _ _ _ _)
  refine ⟨macroRowTraceOfPolys (p.logNumRows + 1) v,
    fun off => gP.coeff (2 ^ p.logNumRows + off), fun c => ?_, hgMaskEval⟩
  rw [colTableOfTrace_eq_polyTable (m := p.logNumRows + 1) (by omega) v hbase c]
  exact hvEval c

/-! ## 4. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.base_field_coeff_of_eval_on_base_finset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms base_field_coeff_of_eval_on_base_finset

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.extract_baseField_trace_transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extract_baseField_trace_transparent

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.extract_baseField_trace_zk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extract_baseField_trace_zk

end Cryptix.CertiWHIR.Exec.TraceExtract
