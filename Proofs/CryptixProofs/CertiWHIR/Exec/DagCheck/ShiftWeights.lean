import CryptixProofs.CertiWHIR.Exec.DagCheck.Core

/-!
# O(m) Certified DAG Checker for Shift-Batching Weights (`evalShiftBatchWeights`)

Verifies that four compiled `WhirVerDag` registers `(wA, wB, wS, wC)` compute
`Hop4Air.evalShiftBatchWeights` at `(z0, z1, muA, muB, muC, muD, zHi[0..m-3], zWhir[0..m-1])`
in `O(m)` time with zero exponential (`3^m`) monomial blowup:

1. **`checkEqSucc` (`O(m)`):** peels the linear sum of `n` successor terms from the DAG
   (handling Rust's `k = 0` / `k = 1` FMA-fusion swap, operand swaps, and P0-2 copy buffers),
   verifies the prefix chain `pref_j = ∏_{i < j} y_i (1 - z_i)` and reverse suffix chain
   `suf_k = ∏_{i ≥ k} eqBit(y_i, z_i)` inductively via zero-allocation `≤ 4`-monomial
   `evalDagSPolySmall` checks, and matches each summand directly to `Blake2b512Air.eqSucc`
   over `Fp5Model`.
2. **`checkShiftWeights` (`O(m)`):**
   - locates an untrusted `ShiftWitness` `(eqCur, eqRest, eqSucc2, eqSucc3, pa, pb, pc, pd)` from
     `(wC, wS)`,
   - validates the global `O(m)` factors (`eqCur`, `eqRest` via `Core.checkEqEvalAny`;
     `eqSucc2`, `eqSucc3` via `checkEqSucc`),
   - treats those verified registers as `SPoly` atoms to certify `wC = baseW`, `(pa, pc)`,
     `(pb, pd)`, and finally `(wA, wB, wS)` via small (`≤ 32`-monomial) canonical `SPoly`
     identities.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.DagCheck

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.WhirVerSchedule

/-! ## 1. Array Slice & `Fp5Model` Algebra Helpers -/

private theorem extract_ofFn_eq {α : Type} (n start : Nat) (f : Fin n → α)
    (hs : start ≤ n) :
    (Array.ofFn f).extract start n =
      Array.ofFn (n := n - start) fun i => f ⟨start + i.val, by omega⟩ := by
  apply Array.ext
  · simp [Array.size_extract]
  · intro i hi1 hi2
    rw [Array.getElem_extract, Array.getElem_ofFn, Array.getElem_ofFn]

private theorem ofFn_getElem!_eq (regs : Nat → GoldilocksExt5) (base n i : Nat) (hi : i < n) :
    (Array.ofFn (n := n) fun k => regs (base + k.val))[i]! = regs (base + i) := by
  rw [getElem!_pos _ i (by simp [hi]), Array.getElem_ofFn]

private theorem eqBit_toModel (a b : GoldilocksExt5) :
    (eqBit a b).toModel = (1 - a.toModel) * (1 - b.toModel) + a.toModel * b.toModel := by
  unfold eqBit
  rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_mul,
    ext5_toModel_sub, ext5_toModel_sub, ext5_toModel_one]

private theorem ext5_toModel_one_inst : ((1 : GoldilocksExt5)).toModel = 1 :=
  ext5_toModel_one

private theorem ext5_toModel_sub_inst (a b : GoldilocksExt5) :
    (a - b).toModel = a.toModel - b.toModel :=
  ext5_toModel_sub a b

private theorem ext5_toModel_mul_inst (a b : GoldilocksExt5) :
    (a * b).toModel = a.toModel * b.toModel :=
  ext5_toModel_mul a b

private theorem eqLane_toModel (L : Fin 4) (a b : GoldilocksExt5) :
    (eqLane L a b).toModel =
      (if L.val % 2 == 1 then a.toModel else 1 - a.toModel) *
      (if L.val / 2 == 1 then b.toModel else 1 - b.toModel) := by
  unfold eqLane
  rw [ext5_toModel_mul_inst]
  split_ifs
  · rfl
  · rw [ext5_toModel_sub_inst, ext5_toModel_one_inst]
  · rw [ext5_toModel_sub_inst, ext5_toModel_one_inst]
  · rw [ext5_toModel_sub_inst, ext5_toModel_sub_inst, ext5_toModel_one_inst]

private theorem rotP1_toModel (z0 z1 y0 y1 : GoldilocksExt5) :
    (rotP1 z0 z1 y0 y1).toModel =
      (1 - z0.toModel) * (1 - z1.toModel) * (y0.toModel * (1 - y1.toModel)) +
      (z0.toModel * (1 - z1.toModel)) * ((1 - y0.toModel) * y1.toModel) +
      ((1 - z0.toModel) * z1.toModel) * (y0.toModel * y1.toModel) +
      (z0.toModel * z1.toModel) * ((1 - y0.toModel) * (1 - y1.toModel)) := by
  unfold rotP1
  simp only [ext5_toModel_add, ext5_toModel_mul, eqLane_toModel]
  rfl

private theorem rotM1_toModel (z0 z1 y0 y1 : GoldilocksExt5) :
    (rotM1 z0 z1 y0 y1).toModel =
      (1 - z0.toModel) * (1 - z1.toModel) * (y0.toModel * y1.toModel) +
      (z0.toModel * (1 - z1.toModel)) * ((1 - y0.toModel) * (1 - y1.toModel)) +
      ((1 - z0.toModel) * z1.toModel) * (y0.toModel * (1 - y1.toModel)) +
      (z0.toModel * z1.toModel) * ((1 - y0.toModel) * y1.toModel) := by
  unfold rotM1
  simp only [ext5_toModel_add, ext5_toModel_mul, eqLane_toModel]
  rfl

/-! ## 2. Exact `Fp5Model` Characterization of `Blake2b512Air.eqSucc` -/

/-- Exact `Fp5Model` prefix product `∏_{i < j} y_i * (1 - z_i)`. -/
noncomputable def eqSuccPrefModel (regs : Nat → GoldilocksExt5) (baseY baseZ : Nat) :
    Nat → Fp5Model
  | 0 => 1
  | j + 1 =>
    eqSuccPrefModel regs baseY baseZ j *
      ((regs (baseY + j)).toModel * (1 - (regs (baseZ + j)).toModel))

/-- Exact `Fp5Model` equality product `∏_{i < len} eqBit(y_i, z_i)`. -/
noncomputable def eqProdModel (regs : Nat → GoldilocksExt5) (baseY baseZ : Nat) :
    Nat → Fp5Model
  | 0 => 1
  | k + 1 =>
    eqProdModel regs baseY baseZ k *
      ((1 - (regs (baseY + k)).toModel) * (1 - (regs (baseZ + k)).toModel) +
        (regs (baseY + k)).toModel * (regs (baseZ + k)).toModel)

private theorem eqProdModel_shift (regs : Nat → GoldilocksExt5) (baseY baseZ : Nat) :
    ∀ (len : Nat),
      ((1 - (regs baseY).toModel) * (1 - (regs baseZ).toModel) +
        (regs baseY).toModel * (regs baseZ).toModel) *
        eqProdModel regs (baseY + 1) (baseZ + 1) len =
      eqProdModel regs baseY baseZ (len + 1)
  | 0 => by simp [eqProdModel]
  | len + 1 => by
    have ih := eqProdModel_shift regs baseY baseZ len
    unfold eqProdModel
    have hY : baseY + 1 + len = baseY + (len + 1) := by omega
    have hZ : baseZ + 1 + len = baseZ + (len + 1) := by omega
    rw [hY, hZ, ← mul_assoc, ih]

/-- Exact `j`-th summand of `Blake2b512Air.eqSucc` over `Fp5Model`. -/
noncomputable def eqSuccTermModel (regs : Nat → GoldilocksExt5)
    (baseY baseZ n j : Nat) : Fp5Model :=
  eqSuccPrefModel regs baseY baseZ j *
    ((1 - (regs (baseY + j)).toModel) * (regs (baseZ + j)).toModel) *
    eqProdModel regs (baseY + (j + 1)) (baseZ + (j + 1)) (n - (j + 1))

/-- Exact partial sum `∑_{j < k} eqSuccTermModel regs baseY baseZ n j`. -/
noncomputable def eqSuccPartialModel (regs : Nat → GoldilocksExt5)
    (baseY baseZ n : Nat) : Nat → Fp5Model
  | 0 => 0
  | k + 1 => eqSuccPartialModel regs baseY baseZ n k + eqSuccTermModel regs baseY baseZ n k

private theorem range'_foldl_eqBit_toModel (regs : Nat → GoldilocksExt5)
    (baseY baseZ : Nat) (y z : Array GoldilocksExt5) :
    ∀ (len start : Nat) (init : GoldilocksExt5),
      (∀ i, start ≤ i → i < start + len →
        y[i]! = regs (baseY + i) ∧ z[i]! = regs (baseZ + i)) →
      ((List.range' start len).foldl
        (fun s i => s.mul (eqBit y[i]! z[i]!)) init).toModel =
      init.toModel * eqProdModel regs (baseY + start) (baseZ + start) len
  | 0, _, init, _ => by simp [eqProdModel]
  | len + 1, start, init, h => by
    rw [List.range'_succ, List.foldl_cons]
    have h0 := h start (Nat.le_refl _) (by omega)
    have ih := range'_foldl_eqBit_toModel regs baseY baseZ y z len (start + 1)
      (init.mul (eqBit y[start]! z[start]!))
      (fun i h1 h2 => h i (by omega) (by omega))
    rw [ih, ext5_toModel_mul, h0.1, h0.2, eqBit_toModel, mul_assoc]
    have hY : baseY + (start + 1) = baseY + start + 1 := by omega
    have hZ : baseZ + (start + 1) = baseZ + start + 1 := by omega
    rw [hY, hZ, eqProdModel_shift]

private theorem range_foldl_eqSucc_toModel (regs : Nat → GoldilocksExt5)
    (baseY baseZ n : Nat) (y z : Array GoldilocksExt5)
    (harr : ∀ i < n, y[i]! = regs (baseY + i) ∧ z[i]! = regs (baseZ + i)) :
    ∀ (k : Nat), k ≤ n →
      let st := (List.range k).foldl
        (fun (p : GoldilocksExt5 × GoldilocksExt5) j =>
          let suf := (List.range' (j + 1) (n - (j + 1))).foldl
            (fun s i => s.mul (eqBit y[i]! z[i]!)) GoldilocksExt5.one
          let term := (p.2.mul ((GoldilocksExt5.one.sub y[j]!).mul z[j]!)).mul suf
          (p.1.add term, p.2.mul (y[j]!.mul (GoldilocksExt5.one.sub z[j]!))))
        (GoldilocksExt5.zero, GoldilocksExt5.one)
      st.1.toModel = eqSuccPartialModel regs baseY baseZ n k ∧
      st.2.toModel = eqSuccPrefModel regs baseY baseZ k
  | 0, _ => by
    simp [eqSuccPartialModel, eqSuccPrefModel, ext5_toModel_zero, ext5_toModel_one]
  | k + 1, hk => by
    have ih := range_foldl_eqSucc_toModel regs baseY baseZ n y z harr k (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only at ih ⊢
    have hkb := harr k (by omega)
    have hsuf := range'_foldl_eqBit_toModel regs baseY baseZ y z (n - (k + 1)) (k + 1)
      GoldilocksExt5.one (fun i h1 h2 => harr i (by omega))
    rw [ext5_toModel_one, one_mul] at hsuf
    constructor
    · rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_mul,
        ext5_toModel_sub, ext5_toModel_one, hkb.1, hkb.2, ih.1, ih.2, hsuf]
      rfl
    · rw [ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one,
        hkb.1, hkb.2, ih.2]
      rfl

private theorem forIn_id_yield_eq_foldl {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    forIn (m := Id) l init (fun a b => ForInStep.yield (f a b)) =
      l.foldl (fun b a => f a b) init := by
  exact List.forIn_pure_yield_eq_foldl (m := Id) (l := l) f init

/-- Exact `Fp5Model` formula for `Blake2b512Air.eqSucc` on contiguous register slices. -/
theorem eqSucc_ofFn_toModel (regs : Nat → GoldilocksExt5) (baseY baseZ n : Nat) :
    (eqSucc (Array.ofFn (n := n) fun i => regs (baseY + i.val))
            (Array.ofFn (n := n) fun i => regs (baseZ + i.val))).toModel =
      eqSuccPartialModel regs baseY baseZ n n := by
  unfold eqSucc
  have hySz : (Array.ofFn (n := n) fun i => regs (baseY + i.val)).size = n := by simp
  have hzSz : (Array.ofFn (n := n) fun i => regs (baseZ + i.val)).size = n := by simp
  simp only [hySz, hzSz, Nat.min_self]
  change (Id.run (do
    let mut acc := GoldilocksExt5.zero
    let mut pref := GoldilocksExt5.one
    for j in [0:n] do
      let yj := (Array.ofFn (n := n) fun i => regs (baseY + i.val))[j]!
      let zj := (Array.ofFn (n := n) fun i => regs (baseZ + i.val))[j]!
      let mut suf := GoldilocksExt5.one
      for i in [j + 1:n] do
        suf := suf.mul (eqBit (Array.ofFn (n := n) fun i => regs (baseY + i.val))[i]!
                              (Array.ofFn (n := n) fun i => regs (baseZ + i.val))[i]!)
      let term := (pref.mul ((GoldilocksExt5.one.sub yj).mul zj)).mul suf
      acc := acc.add term
      pref := pref.mul (yj.mul (GoldilocksExt5.one.sub zj))
    return acc)).toModel = _
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    ← List.range_eq_range', forIn_id_yield_eq_foldl]
  have h := range_foldl_eqSucc_toModel regs baseY baseZ n
    (Array.ofFn (n := n) fun i => regs (baseY + i.val))
    (Array.ofFn (n := n) fun i => regs (baseZ + i.val))
    (fun i hi => ⟨ofFn_getElem!_eq regs baseY n i hi, ofFn_getElem!_eq regs baseZ n i hi⟩)
    n (Nat.le_refl _)
  exact h.1

private theorem linTermsSum_reverse (regs : Nat → GoldilocksExt5) :
    ∀ (ts : List LinTerm), linTermsSum regs ts.reverse = linTermsSum regs ts
  | [] => rfl
  | t :: ts => by
    rw [List.reverse_cons, linTermsSum_append, linTermsSum_reverse regs ts,
      linTermsSum_cons, linTermsSum_cons, linTermsSum_nil, add_zero, add_comm]

private theorem linTermsSum_take_eq_eqSuccPartialModel (regs : Nat → GoldilocksExt5)
    (baseY baseZ n : Nat) (ts : List LinTerm) (hlen : ts.length = n)
    (hmatch : ∀ (j : Nat) (hj : j < ts.length),
      ts[j].evalModel regs = eqSuccTermModel regs baseY baseZ n j) :
    ∀ (k : Nat), k ≤ n →
      linTermsSum regs (ts.take k) = eqSuccPartialModel regs baseY baseZ n k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < ts.length := by omega
    rw [List.take_succ_eq_append_getElem hlt, linTermsSum_append,
      linTermsSum_take_eq_eqSuccPartialModel regs baseY baseZ n ts hlen hmatch k (by omega),
      linTermsSum_cons, linTermsSum_nil, add_zero, hmatch k hlt]
    rfl

/-! ## 3. Zero-Allocation Small `SPoly` Atom Checkers & `O(m)` `checkEqSucc` -/

/-- Zero-allocation small-`SPoly` evaluator for a single `LinTerm`. -/
private def evalLinTermSPolySmall (idx : DagIndex) (atoms : Nat → Option Nat) (fuel : Nat) :
    LinTerm → Option SPoly
  | .reg r => evalDagSPolySmall idx atoms fuel r
  | .prod a b =>
    match evalDagSPolySmall idx atoms fuel a, evalDagSPolySmall idx atoms fuel b with
    | some pa, some pb => some (SPoly.mul pa pb)
    | _, _ => none

/-- Check that a `LinTerm` evaluates to `expected : SPoly` under `evalLinTermSPolySmall`. -/
private def checkLinTermSPolySmall (idx : DagIndex) (atoms : Nat → Option Nat) (fuel : Nat)
    (t : LinTerm) (expected : SPoly) : Bool :=
  match evalLinTermSPolySmall idx atoms fuel t with
  | some p => p == expected
  | none => false

private theorem checkLinTermSPolySmall_sound {idx : DagIndex} {atoms : Nat → Option Nat}
    {fuel : Nat} {t : LinTerm} {expected : SPoly}
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (h : checkLinTermSPolySmall idx atoms fuel t expected = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel) :
    t.evalModel regs = expected.eval env := by
  unfold checkLinTermSPolySmall at h
  cases t with
  | reg r =>
    unfold evalLinTermSPolySmall at h
    cases he : evalDagSPolySmall idx atoms fuel r with
    | none => simp [he] at h
    | some p =>
      simp only [he] at h
      exact (evalDagSPolySmall_sound hs hatoms he).trans (SPoly.eval_eq_of_beq env h)
  | prod a b =>
    unfold evalLinTermSPolySmall at h
    cases ha : evalDagSPolySmall idx atoms fuel a with
    | none => simp [ha] at h
    | some pa =>
      cases hb : evalDagSPolySmall idx atoms fuel b with
      | none => simp [ha, hb] at h
      | some pb =>
        simp only [ha, hb] at h
        have hpa := evalDagSPolySmall_sound hs hatoms ha
        have hpb := evalDagSPolySmall_sound hs hatoms hb
        have hmul : (LinTerm.prod a b).evalModel regs = (SPoly.mul pa pb).eval env := by
          rw [LinTerm.evalModel_prod, hpa, hpb, SPoly.eval_mul]
        exact hmul.trans (SPoly.eval_eq_of_beq env h)

/-- Check that a DAG register evaluates to `expected : SPoly` via `evalDagSPolySmall`. -/
@[inline] private def checkDagSPolySmallEq (idx : DagIndex) (atoms : Nat → Option Nat)
    (fuel r : Nat) (expected : SPoly) : Bool :=
  match evalDagSPolySmall idx atoms fuel r with
  | some p => p == expected
  | none => false

private theorem checkDagSPolySmallEq_sound {idx : DagIndex} {atoms : Nat → Option Nat}
    {fuel r : Nat} {expected : SPoly}
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (h : checkDagSPolySmallEq idx atoms fuel r expected = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel) :
    (regs r).toModel = expected.eval env := by
  unfold checkDagSPolySmallEq at h
  cases he : evalDagSPolySmall idx atoms fuel r with
  | none => simp [he] at h
  | some p =>
    simp only [he] at h
    exact (evalDagSPolySmall_sound hs hatoms he).trans (SPoly.eval_eq_of_beq env h)

/-- Generic ordered list-based atom map: maps the first matching register in `atomRegs` to its
list index (sound unconditionally even if two entries in `atomRegs` coincide). -/
private def atomsOfListGo : Nat → List Nat → Nat → Option Nat
  | _, [], _ => none
  | k, r :: rs, reg => if reg == r then some k else atomsOfListGo (k + 1) rs reg

@[inline] private def atomsOfList (atomRegs : List Nat) (reg : Nat) : Option Nat :=
  atomsOfListGo 0 atomRegs reg

private noncomputable def envOfList (regs : Nat → GoldilocksExt5) (atomRegs : List Nat)
    (v : Nat) : Fp5Model :=
  match atomRegs[v]? with
  | some r => (regs r).toModel
  | none => 0

private theorem atomsOfListGo_sound (regs : Nat → GoldilocksExt5) :
    ∀ (atomRegs : List Nat) (k reg v : Nat),
      atomsOfListGo k atomRegs reg = some v →
      ∃ d, v = k + d ∧ atomRegs[d]? = some reg
  | [], _, _, _, h => by cases h
  | r :: rs, k, reg, v, h => by
    unfold atomsOfListGo at h
    split_ifs at h with hbeq
    · cases h
      exact ⟨0, by omega, by simp [beq_iff_eq.mp hbeq]⟩
    · obtain ⟨d, hv, hget⟩ := atomsOfListGo_sound regs rs (k + 1) reg v h
      exact ⟨d + 1, by omega, by simpa using hget⟩

private theorem atomsOfList_sound (regs : Nat → GoldilocksExt5) (atomRegs : List Nat) :
    ∀ reg v, atomsOfList atomRegs reg = some v →
      envOfList regs atomRegs v = (regs reg).toModel := by
  intro reg v h
  obtain ⟨d, hv, hget⟩ := atomsOfListGo_sound regs atomRegs 0 reg v h
  have hd : v = d := by omega
  subst hd
  simp [envOfList, hget]

/-- `SPoly` single-bit equality `(1 - a)(1 - b) + a * b`. -/
private def eqBitP (a b : SPoly) : SPoly :=
  (1 - a) * (1 - b) + a * b

@[simp] private theorem eval_eqBitP (env : Nat → Fp5Model) (a b : SPoly) :
    (eqBitP a b).eval env =
      (1 - a.eval env) * (1 - b.eval env) + a.eval env * b.eval env := by
  simp [eqBitP]

/-- `SPoly` templates for `checkEqSucc` (`≤ 4` monomials each). -/
private def prefBaseP : SPoly := SPoly.var 0 * (1 - SPoly.var 1)
private def prefStepP : SPoly := SPoly.var 0 * (SPoly.var 1 * (1 - SPoly.var 2))
private def sufStepP : SPoly := SPoly.var 0 * eqBitP (SPoly.var 1) (SPoly.var 2)
private def succ1P : SPoly := (1 - SPoly.var 0) * SPoly.var 1
private def succTerm0P : SPoly := ((1 - SPoly.var 1) * SPoly.var 2) * SPoly.var 0
private def succTermMidP : SPoly :=
  (SPoly.var 0 * ((1 - SPoly.var 2) * SPoly.var 3)) * SPoly.var 1
private def succTermLastP : SPoly := SPoly.var 0 * ((1 - SPoly.var 1) * SPoly.var 2)

/-- Reorder peeled `eqSucc` summands from outermost-first to index `0..n-1`,
optionally undoing Rust `compile_whir_ver_dag`'s `k = 0 / k = 1` FMA-fusion swap. -/
def canonicalizeEqSuccTerms (terms : List LinTerm) (swap01 : Bool) : List LinTerm :=
  let rev := terms.reverse
  if swap01 then
    match rev with
    | a :: b :: rest => b :: a :: rest
    | _ => rev
  else rev

private theorem length_canonicalizeEqSuccTerms (terms : List LinTerm) (swap01 : Bool) :
    (canonicalizeEqSuccTerms terms swap01).length = terms.length := by
  unfold canonicalizeEqSuccTerms
  have hrevLen : terms.reverse.length = terms.length := List.length_reverse
  split_ifs
  · cases hrev : terms.reverse with
    | nil => rw [hrev] at hrevLen; exact hrevLen
    | cons a tl =>
      cases tl with
      | nil => rw [hrev] at hrevLen; exact hrevLen
      | cons b rest =>
        rw [hrev] at hrevLen
        simpa [List.length_cons] using hrevLen
  · exact hrevLen

private theorem linTermsSum_canonicalizeEqSuccTerms (regs : Nat → GoldilocksExt5)
    (terms : List LinTerm) (swap01 : Bool) :
    linTermsSum regs (canonicalizeEqSuccTerms terms swap01) = linTermsSum regs terms := by
  unfold canonicalizeEqSuccTerms
  split_ifs
  · cases hrev : terms.reverse with
    | nil => rw [← linTermsSum_reverse regs terms, hrev]
    | cons a tl =>
      cases tl with
      | nil => rw [← linTermsSum_reverse regs terms, hrev]
      | cons b rest =>
        rw [← linTermsSum_reverse regs terms, hrev]
        simp only [linTermsSum_cons]
        ring
  · exact linTermsSum_reverse regs terms

/-- Untrusted witness for `O(m)` verification of `Blake2b512Air.eqSucc` (`n ≥ 2`). -/
structure EqSuccWitness where
  swap01 : Bool
  prefs  : Array Nat
  sufs   : Array Nat
  deriving DecidableEq, Repr

/-- Check `r = y_0 * (1 - z_0)`. -/
@[inline] private def checkPrefBase (idx : DagIndex) (rY rZ r : Nat) : Bool :=
  checkDagSPolySmallEq idx (atomsOfList [rY, rZ]) 10 r prefBaseP

/-- Check `r = prevPref * (y * (1 - z))`. -/
@[inline] private def checkPrefStep (idx : DagIndex) (rY rZ prevPref r : Nat) : Bool :=
  checkDagSPolySmallEq idx (atomsOfList [prevPref, rY, rZ]) 10 r prefStepP

/-- Check `r = nextSuf * eqBit(y, z)`. -/
@[inline] private def checkSufStep (idx : DagIndex) (rY rZ nextSuf r : Nat) : Bool :=
  checkDagSPolySmallEq idx (atomsOfList [nextSuf, rY, rZ]) 10 r sufStepP

/-- Check `r = (1 - y) * z`. -/
@[inline] private def checkSucc1 (idx : DagIndex) (rY rZ r : Nat) : Bool :=
  checkDagSPolySmallEq idx (atomsOfList [rY, rZ]) 10 r succ1P

/-- Check `t = ((1 - y_0) * z_0) * suf1`. -/
@[inline] private def checkSuccTerm0 (idx : DagIndex) (rY rZ suf1 : Nat) (t : LinTerm) : Bool :=
  checkLinTermSPolySmall idx (atomsOfList [suf1, rY, rZ]) 12 t succTerm0P

/-- Check `t = (pref * ((1 - y) * z)) * suf`. -/
@[inline] private def checkSuccTermMid (idx : DagIndex) (rY rZ pref suf : Nat)
    (t : LinTerm) : Bool :=
  checkLinTermSPolySmall idx (atomsOfList [pref, suf, rY, rZ]) 12 t succTermMidP

/-- Check `t = pref * ((1 - y) * z)`. -/
@[inline] private def checkSuccTermLast (idx : DagIndex) (rY rZ pref : Nat)
    (t : LinTerm) : Bool :=
  checkLinTermSPolySmall idx (atomsOfList [pref, rY, rZ]) 12 t succTermLastP

/-- Inductively verify `prefs[0..k-1]` against `eqSuccPrefModel` (`prefs[j] = pref_{j+1}`). -/
private def verifyEqSuccPrefs (idx : DagIndex) (baseY baseZ : Nat) (prefs : Array Nat) :
    Nat → Bool
  | 0 => true
  | 1 => checkPrefBase idx baseY baseZ prefs[0]!
  | k + 2 =>
    verifyEqSuccPrefs idx baseY baseZ prefs (k + 1) &&
    checkPrefStep idx (baseY + (k + 1)) (baseZ + (k + 1)) prefs[k]! prefs[k + 1]!

private theorem verifyEqSuccPrefs_sound {idx : DagIndex} {baseY baseZ : Nat}
    {prefs : Array Nat} {regs : Nat → GoldilocksExt5}
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∀ (k : Nat), verifyEqSuccPrefs idx baseY baseZ prefs k = true →
      ∀ j < k, (regs prefs[j]!).toModel = eqSuccPrefModel regs baseY baseZ (j + 1)
  | 0, _, _, hj => by omega
  | 1, h, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    have hchk := checkDagSPolySmallEq_sound h hs (atomsOfList_sound regs [baseY, baseZ])
    simp only [prefBaseP, SPoly.eval_mul_inst, SPoly.eval_sub_inst, SPoly.eval_one_inst,
      SPoly.eval_var, envOfList, List.getElem?_cons_zero, List.getElem?_cons_succ] at hchk
    simpa [eqSuccPrefModel] using hchk
  | k + 2, h, j, hj => by
    unfold verifyEqSuccPrefs at h
    obtain ⟨hprev, hstep⟩ := Bool.and_eq_true_iff.mp h
    have ih := verifyEqSuccPrefs_sound hs (k + 1) hprev
    by_cases hlt : j < k + 1
    · exact ih j hlt
    · have hjeq : j = k + 1 := by omega
      subst hjeq
      have hchk := checkDagSPolySmallEq_sound hstep hs
        (atomsOfList_sound regs [prefs[k]!, baseY + (k + 1), baseZ + (k + 1)])
      simp only [prefStepP, SPoly.eval_mul_inst, SPoly.eval_sub_inst, SPoly.eval_one_inst,
        SPoly.eval_var, envOfList, List.getElem?_cons_zero, List.getElem?_cons_succ] at hchk
      rw [hchk, ih k (by omega)]
      rfl

/-- Inductively verify `sufs[n - 1 - d .. n - 2]` from back to front:
`sufs[k] = ∏_{i = k + 1}^{n - 1} eqBit(y_i, z_i)`. -/
private def verifyEqSuccSufs (idx : DagIndex) (baseY baseZ n : Nat) (sufs : Array Nat) :
    Nat → Bool
  | 0 => true
  | 1 => checkEqBit idx (baseY + (n - 1)) (baseZ + (n - 1)) sufs[n - 2]!
  | d + 2 =>
    verifyEqSuccSufs idx baseY baseZ n sufs (d + 1) &&
    checkSufStep idx (baseY + (n - 2 - d)) (baseZ + (n - 2 - d))
      sufs[n - 2 - d]! sufs[n - 3 - d]!

private theorem verifyEqSuccSufs_sound {idx : DagIndex} {baseY baseZ n : Nat}
    {sufs : Array Nat} {regs : Nat → GoldilocksExt5}
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∀ (d : Nat), d ≤ n - 1 →
      verifyEqSuccSufs idx baseY baseZ n sufs d = true →
      ∀ k, n - 1 - d ≤ k → k < n - 1 →
        (regs sufs[k]!).toModel =
          eqProdModel regs (baseY + (k + 1)) (baseZ + (k + 1)) (n - (k + 1))
  | 0, _, _, _, hlo, hhi => by omega
  | 1, hd, h, k, hlo, hhi => by
    have hk : k = n - 2 := by omega
    subst hk
    have hchk := checkEqBit_toModel h hs
    have hkn : n - 2 + 1 = n - 1 := by omega
    have hlen : n - (n - 1) = 1 := by omega
    rw [hkn, hlen, hchk]
    simp [eqTermExt5, eqProdModel, ext5_toModel_add, ext5_toModel_mul,
      ext5_toModel_sub, ext5_toModel_one]
  | d + 2, hd, h, k, hlo, hhi => by
    unfold verifyEqSuccSufs at h
    obtain ⟨hprev, hstep⟩ := Bool.and_eq_true_iff.mp h
    have ih := verifyEqSuccSufs_sound hs (d + 1) (by omega) hprev
    by_cases hgt : n - 1 - (d + 1) ≤ k
    · exact ih k hgt hhi
    · have hk : k = n - 3 - d := by omega
      subst hk
      have hchk := checkDagSPolySmallEq_sound hstep hs
        (atomsOfList_sound regs [sufs[n - 2 - d]!, baseY + (n - 2 - d), baseZ + (n - 2 - d)])
      simp only [sufStepP, SPoly.eval_mul_inst, eval_eqBitP, SPoly.eval_var, envOfList,
        List.getElem?_cons_zero, List.getElem?_cons_succ] at hchk
      have hnext := ih (n - 2 - d) (by omega) (by omega)
      have h1 : n - 3 - d + 1 = n - 2 - d := by omega
      have h2 : n - (n - 2 - d) = (n - (n - 2 - d + 1)) + 1 := by omega
      have h3 : baseY + (n - 2 - d + 1) = baseY + (n - 2 - d) + 1 := by omega
      have h4 : baseZ + (n - 2 - d + 1) = baseZ + (n - 2 - d) + 1 := by omega
      rw [h1, h2, hchk, hnext, h3, h4, mul_comm, eqProdModel_shift]

/-- Check `ts[j]` against `eqSuccTermModel` at position `j` (`0 ≤ j < n`, `n ≥ 2`). -/
private def checkEqSuccTermAt (idx : DagIndex) (baseY baseZ n : Nat)
    (prefs sufs : Array Nat) (t : LinTerm) (j : Nat) : Bool :=
  if j == 0 then
    checkSuccTerm0 idx baseY baseZ sufs[0]! t
  else if j + 1 == n then
    checkSuccTermLast idx (baseY + j) (baseZ + j) prefs[j - 1]! t
  else
    checkSuccTermMid idx (baseY + j) (baseZ + j) prefs[j - 1]! sufs[j]! t

/-- Verify `ts[0..k-1]` elementwise against `eqSuccTermModel`. -/
private def verifyEqSuccTerms (idx : DagIndex) (baseY baseZ n : Nat)
    (prefs sufs : Array Nat) (ts : Array LinTerm) : Nat → Bool
  | 0 => true
  | k + 1 =>
    verifyEqSuccTerms idx baseY baseZ n prefs sufs ts k &&
    checkEqSuccTermAt idx baseY baseZ n prefs sufs ts[k]! k

private theorem verifyEqSuccTerms_sound {idx : DagIndex} {baseY baseZ n : Nat} (hn : 2 ≤ n)
    {prefs sufs : Array Nat} {ts : Array LinTerm} {regs : Nat → GoldilocksExt5}
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hprefs : ∀ j < n - 1, (regs prefs[j]!).toModel = eqSuccPrefModel regs baseY baseZ (j + 1))
    (hsufs : ∀ k < n - 1,
      (regs sufs[k]!).toModel =
        eqProdModel regs (baseY + (k + 1)) (baseZ + (k + 1)) (n - (k + 1))) :
    ∀ (k : Nat), k ≤ n →
      verifyEqSuccTerms idx baseY baseZ n prefs sufs ts k = true →
      ∀ j < k, (ts[j]!).evalModel regs = eqSuccTermModel regs baseY baseZ n j
  | 0, _, _, _, hj => by omega
  | k + 1, hk, h, j, hj => by
    unfold verifyEqSuccTerms at h
    obtain ⟨hprev, hlast⟩ := Bool.and_eq_true_iff.mp h
    by_cases hlt : j < k
    · exact verifyEqSuccTerms_sound hn hs hprefs hsufs k (by omega) hprev j hlt
    · have hjeq : j = k := by omega
      rw [hjeq]
      unfold checkEqSuccTermAt at hlast
      split_ifs at hlast with hj0 hjlast
      · have hk0 : k = 0 := beq_iff_eq.mp hj0
        subst hk0
        have hchk := checkLinTermSPolySmall_sound hlast hs
          (atomsOfList_sound regs [sufs[0]!, baseY, baseZ])
        simp only [succTerm0P, SPoly.eval_mul_inst, SPoly.eval_sub_inst, SPoly.eval_one_inst,
          SPoly.eval_var, envOfList, List.getElem?_cons_zero, List.getElem?_cons_succ] at hchk
        rw [hchk, hsufs 0 (by omega)]
        simp [eqSuccTermModel, eqSuccPrefModel]
      · have hkn : k + 1 = n := beq_iff_eq.mp hjlast
        have hchk := checkLinTermSPolySmall_sound hlast hs
          (atomsOfList_sound regs [prefs[k - 1]!, baseY + k, baseZ + k])
        simp only [succTermLastP, SPoly.eval_mul_inst, SPoly.eval_sub_inst, SPoly.eval_one_inst,
          SPoly.eval_var, envOfList, List.getElem?_cons_zero, List.getElem?_cons_succ] at hchk
        have hp := hprefs (k - 1) (by omega)
        have hkm : k - 1 + 1 = k := by omega
        rw [hkm] at hp
        have hrem : n - (k + 1) = 0 := by omega
        rw [hchk, hp]
        simp [eqSuccTermModel, hrem, eqProdModel]
      · have hkn : k ≠ 0 := by
          intro hc; exact hj0 (beq_iff_eq.mpr hc)
        have hklt : k < n - 1 := by
          have hne : k + 1 ≠ n := by intro hc; exact hjlast (beq_iff_eq.mpr hc)
          omega
        have hchk := checkLinTermSPolySmall_sound hlast hs
          (atomsOfList_sound regs [prefs[k - 1]!, sufs[k]!, baseY + k, baseZ + k])
        simp only [succTermMidP, SPoly.eval_mul_inst, SPoly.eval_sub_inst, SPoly.eval_one_inst,
          SPoly.eval_var, envOfList, List.getElem?_cons_zero, List.getElem?_cons_succ] at hchk
        have hp := hprefs (k - 1) (by omega)
        have hkm : k - 1 + 1 = k := by omega
        rw [hkm] at hp
        rw [hchk, hp, hsufs k hklt]
        rfl

/-- Verified O(m) validator for `Blake2b512Air.eqSucc` (`n ≥ 2`). -/
def verifyEqSucc (idx : DagIndex) (baseY baseZ n r : Nat) (w : EqSuccWitness) : Bool :=
  if n < 2 then false
  else
    w.prefs.size == n - 1 &&
    w.sufs.size == n - 1 &&
    verifyEqSuccPrefs idx baseY baseZ w.prefs (n - 1) &&
    verifyEqSuccSufs idx baseY baseZ n w.sufs (n - 1) &&
    let terms := peelLinearChain idx (fun _ => false) n r
    let ts := canonicalizeEqSuccTerms terms w.swap01
    ts.length == n &&
    verifyEqSuccTerms idx baseY baseZ n w.prefs w.sufs ts.toArray n

private theorem verifyEqSucc_sound {idx : DagIndex} {baseY baseZ n r : Nat}
    {w : EqSuccWitness} {regs : Nat → GoldilocksExt5}
    (h : verifyEqSucc idx baseY baseZ n r w = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = eqSucc (Array.ofFn (n := n) fun i => regs (baseY + i.val))
                    (Array.ofFn (n := n) fun i => regs (baseZ + i.val)) := by
  unfold verifyEqSucc at h
  split_ifs at h with hn
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨_, _⟩, hprefs⟩, hsufs⟩, ⟨hlen, hterms⟩⟩ := h
  have hn2 : 2 ≤ n := by omega
  have hpS := verifyEqSuccPrefs_sound hs (n - 1) hprefs
  have hsS : ∀ k < n - 1,
      (regs w.sufs[k]!).toModel =
        eqProdModel regs (baseY + (k + 1)) (baseZ + (k + 1)) (n - (k + 1)) := by
    intro k hk
    exact verifyEqSuccSufs_sound hs (n - 1) (Nat.le_refl _) hsufs k (by omega) hk
  set terms := peelLinearChain idx (fun _ => false) n r
  set ts := canonicalizeEqSuccTerms terms w.swap01
  have htS := verifyEqSuccTerms_sound hn2 hs hpS hsS n (Nat.le_refl _) hterms
  have hmatch : ∀ (j : Nat) (hj : j < ts.length),
      ts[j].evalModel regs = eqSuccTermModel regs baseY baseZ n j := by
    intro j hj
    have hjt : j < n := by omega
    have hget : ts.toArray[j]! = ts[j] := by
      rw [getElem!_pos _ j (by simp [hj])]
      simp
    rw [← hget]
    exact htS j hjt
  apply toModel_injective
  rw [eqSucc_ofFn_toModel, peelLinearChain_sound hs n r,
    ← linTermsSum_canonicalizeEqSuccTerms regs terms w.swap01]
  have hsum := linTermsSum_take_eq_eqSuccPartialModel regs baseY baseZ n ts hlen hmatch
    n (Nat.le_refl _)
  have htake : ts.take n = ts := by rw [← hlen, List.take_length]
  rw [htake] at hsum
  exact hsum

/-! ### Untrusted O(m) Witness Producer for `checkEqSucc` -/

@[inline] private def isOneMinusReg (idx : DagIndex) (rSrc r : Nat) : Bool :=
  checkDagSPolySmallEq idx (atomsOfList [rSrc]) 8 r (1 - SPoly.var 0)

private def extractTerm0Suf (idx : DagIndex) (baseY baseZ : Nat) (t : LinTerm) : Option Nat :=
  match t.toProd? idx with
  | none => none
  | some (a, b) =>
    if checkSucc1 idx baseY baseZ a then some b
    else if checkSucc1 idx baseY baseZ b then some a
    else none

private def collectSufsGo (idx : DagIndex) (baseY baseZ : Nat) :
    Nat → Nat → Nat → Array Nat → Option (Array Nat)
  | 0, _, _, acc => some acc
  | rem + 1, k, cur, acc =>
    match peelMul idx cur with
    | none => none
    | some (a, b) =>
      if checkEqBit idx (baseY + k) (baseZ + k) a then
        collectSufsGo idx baseY baseZ rem (k + 1) b (acc.push b)
      else if checkEqBit idx (baseY + k) (baseZ + k) b then
        collectSufsGo idx baseY baseZ rem (k + 1) a (acc.push a)
      else none

private def tryStripPrefLast (idx : DagIndex) (rY rZ a b : Nat) : Option Nat :=
  if idx.reads a rZ then
    match peelMul idx b with
    | some (u, v) =>
      if isOneMinusReg idx rY u then some v
      else if isOneMinusReg idx rY v then some u
      else none
    | none => none
  else if isOneMinusReg idx rY a then
    match peelMul idx b with
    | some (u, v) =>
      if idx.reads u rZ then some v
      else if idx.reads v rZ then some u
      else none
    | none => none
  else if checkSucc1 idx rY rZ a then some b
  else none

private def extractPrefLast (idx : DagIndex) (rY rZ : Nat) (tLast : LinTerm) : Option Nat :=
  match tLast.toProd? idx with
  | none => none
  | some (a, b) =>
    match tryStripPrefLast idx rY rZ a b with
    | some p => some p
    | none => tryStripPrefLast idx rY rZ b a

private def collectPrefsRevGo (idx : DagIndex) (baseY baseZ : Nat) :
    Nat → Nat → Array Nat → Option (Array Nat)
  | 0, _, acc => some acc
  | j + 1, cur, acc =>
    match peelMul idx cur with
    | none => none
    | some (a, b) =>
      if checkPrefBase idx (baseY + (j + 1)) (baseZ + (j + 1)) a then
        collectPrefsRevGo idx baseY baseZ j b (acc.push b)
      else if checkPrefBase idx (baseY + (j + 1)) (baseZ + (j + 1)) b then
        collectPrefsRevGo idx baseY baseZ j a (acc.push a)
      else none

/-- Untrusted O(m) witness finder for `eqSucc` (`n ≥ 2`). -/
private def findEqSuccWitness (idx : DagIndex) (baseY baseZ n r : Nat) :
    Option EqSuccWitness := do
  if n < 2 then failure
  let terms := peelLinearChain idx (fun _ => false) n r
  if terms.length != n then failure
  let rev := terms.reverse
  let (swap01, suf1) ←
    match rev with
    | t0 :: t1 :: _ =>
      match extractTerm0Suf idx baseY baseZ t1 with
      | some s => some (true, s)
      | none =>
        match extractTerm0Suf idx baseY baseZ t0 with
        | some s => some (false, s)
        | none => none
    | _ => none
  let sufs ← collectSufsGo idx baseY baseZ (n - 2) 1 suf1 #[suf1]
  let tLast := terms.head!
  let prefLast ← extractPrefLast idx (baseY + (n - 1)) (baseZ + (n - 1)) tLast
  let prefsRev ← collectPrefsRevGo idx baseY baseZ (n - 2) prefLast #[prefLast]
  some { swap01, prefs := prefsRev.reverse, sufs }

/-- O(m) certified checker verifying that DAG register `r` computes
`Blake2b512Air.eqSucc y z` on contiguous register slices `(baseY..baseY+n-1)` and
`(baseZ..baseZ+n-1)`. -/
def checkEqSucc (idx : DagIndex) (baseY baseZ n r : Nat) : Bool :=
  match n with
  | 0 => idx.literalThroughCopy r Goldilocks.zero
  | 1 => checkSucc1 idx baseY baseZ r
  | _ + 2 =>
    match findEqSuccWitness idx baseY baseZ n r with
    | none => false
    | some w => verifyEqSucc idx baseY baseZ n r w

/-- Soundness of `checkEqSucc`: exact equality with `Blake2b512Air.eqSucc` in `GoldilocksExt5`. -/
theorem checkEqSucc_sound {idx : DagIndex} {baseY baseZ n r : Nat}
    {regs : Nat → GoldilocksExt5}
    (h : checkEqSucc idx baseY baseZ n r = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = eqSucc (Array.ofFn (n := n) fun i => regs (baseY + i.val))
                    (Array.ofFn (n := n) fun i => regs (baseZ + i.val)) := by
  cases n with
  | zero =>
    unfold checkEqSucc at h
    apply toModel_injective
    rw [idx.literalThroughCopy_toModel h hs, gl_toZMod_zero, map_zero, eqSucc_ofFn_toModel]
    rfl
  | succ k =>
    cases k with
    | zero =>
      unfold checkEqSucc at h
      apply toModel_injective
      have hchk := checkDagSPolySmallEq_sound h hs (atomsOfList_sound regs [baseY, baseZ])
      simp only [succ1P, SPoly.eval_mul_inst, SPoly.eval_sub_inst, SPoly.eval_one_inst,
        SPoly.eval_var, envOfList, List.getElem?_cons_zero, List.getElem?_cons_succ] at hchk
      rw [hchk, eqSucc_ofFn_toModel]
      simp [eqSuccPartialModel, eqSuccTermModel, eqSuccPrefModel, eqProdModel]
    | succ m =>
      unfold checkEqSucc at h
      cases hf : findEqSuccWitness idx baseY baseZ (m + 2) r with
      | none => simp [hf] at h
      | some w =>
        simp only [hf] at h
        exact verifyEqSucc_sound h hs

/-! ## 4. Local `SPoly` Specifications for `(baseW, pa, pc, pb, pd, wA, wB, wS)` -/

/-- `SPoly` rotation kernel `rot_p1(z0, z1, y0, y1)`. -/
private def rotP1P (z0 z1 y0 y1 : SPoly) : SPoly :=
  let t0 := eqLane ⟨0, by decide⟩ z0 z1 * eqLane ⟨1, by decide⟩ y0 y1
  let t1 := eqLane ⟨1, by decide⟩ z0 z1 * eqLane ⟨2, by decide⟩ y0 y1
  let t2 := eqLane ⟨2, by decide⟩ z0 z1 * eqLane ⟨3, by decide⟩ y0 y1
  let t3 := eqLane ⟨3, by decide⟩ z0 z1 * eqLane ⟨0, by decide⟩ y0 y1
  ((t0 + t1) + t2) + t3

/-- `SPoly` rotation kernel `rot_m1(z0, z1, y0, y1)`. -/
private def rotM1P (z0 z1 y0 y1 : SPoly) : SPoly :=
  let t0 := eqLane ⟨0, by decide⟩ z0 z1 * eqLane ⟨3, by decide⟩ y0 y1
  let t1 := eqLane ⟨1, by decide⟩ z0 z1 * eqLane ⟨0, by decide⟩ y0 y1
  let t2 := eqLane ⟨2, by decide⟩ z0 z1 * eqLane ⟨1, by decide⟩ y0 y1
  let t3 := eqLane ⟨3, by decide⟩ z0 z1 * eqLane ⟨2, by decide⟩ y0 y1
  ((t0 + t1) + t2) + t3

private theorem eval_eqLaneP (env : Nat → Fp5Model) (L : Fin 4) (a b : SPoly) :
    (eqLane L a b).eval env =
      (if L.val % 2 == 1 then a.eval env else 1 - a.eval env) *
      (if L.val / 2 == 1 then b.eval env else 1 - b.eval env) := by
  unfold eqLane
  fin_cases L <;> simp

private theorem eval_rotP1P {env : Nat → Fp5Model} {z0 z1 y0 y1 : SPoly}
    {a b c d : GoldilocksExt5}
    (h0 : z0.eval env = a.toModel) (h1 : z1.eval env = b.toModel)
    (h2 : y0.eval env = c.toModel) (h3 : y1.eval env = d.toModel) :
    (rotP1P z0 z1 y0 y1).eval env = (rotP1 a b c d).toModel := by
  unfold rotP1P
  simp only [SPoly.eval_add_inst, SPoly.eval_mul_inst, eval_eqLaneP, h0, h1, h2, h3]
  rw [rotP1_toModel]
  rfl

private theorem eval_rotM1P {env : Nat → Fp5Model} {z0 z1 y0 y1 : SPoly}
    {a b c d : GoldilocksExt5}
    (h0 : z0.eval env = a.toModel) (h1 : z1.eval env = b.toModel)
    (h2 : y0.eval env = c.toModel) (h3 : y1.eval env = d.toModel) :
    (rotM1P z0 z1 y0 y1).eval env = (rotM1 a b c d).toModel := by
  unfold rotM1P
  simp only [SPoly.eval_add_inst, SPoly.eval_mul_inst, eval_eqLaneP, h0, h1, h2, h3]
  rw [rotM1_toModel]
  rfl

/-- Atom list for `baseW`: `[z0, z1, b0, b1, eqCur]`. -/
private def baseWAtomRegs (eqCur : Nat) : List Nat :=
  [DagReg.z0, DagReg.z1, DagReg.zWhir, DagReg.zWhir + 1, eqCur]

/-- Canonical `SPoly` for `baseW = eqBit(z0, b0) * eqBit(z1, b1) * eqCur` (16 monomials). -/
private def baseWSPoly : SPoly :=
  eqBitP (SPoly.var 0) (SPoly.var 2) * eqBitP (SPoly.var 1) (SPoly.var 3) * SPoly.var 4

/-- Atom list for `(pa, pc)`: `[zHi[0], zHi[1], xHi[0], xHi[1], eqSucc2]`. -/
private def paPcAtomRegs (eqSucc2 : Nat) : List Nat :=
  [DagReg.zHi, DagReg.zHi + 1, DagReg.zWhir + 2, DagReg.zWhir + 3, eqSucc2]

/-- Canonical `SPoly` for `eqPiA = eqBit(zh0, xh0) * eqBit(zh1, xh1) * eqSucc2` (16 monomials). -/
private def paSPoly : SPoly :=
  eqBitP (SPoly.var 0) (SPoly.var 2) * eqBitP (SPoly.var 1) (SPoly.var 3) * SPoly.var 4

/-- Canonical `SPoly` for `eqPiC = eqBit(zh0, xh0) * eqBit(1 - zh1, xh1) * eqSucc2` (12 monomials). -/
private def pcSPoly : SPoly :=
  eqBitP (SPoly.var 0) (SPoly.var 2) * eqBitP (1 - SPoly.var 1) (SPoly.var 3) * SPoly.var 4

/-- Atom list for `(pb, pd)` when `m ≥ 6`:
`[zHi[0], zHi[1], zHi[2], xHi[0], xHi[1], xHi[2], eqSucc3, eqRest]`. -/
private def pbPdAtomRegs (eqSucc3 eqRest : Nat) : List Nat :=
  [DagReg.zHi, DagReg.zHi + 1, DagReg.zHi + 2,
   DagReg.zWhir + 2, DagReg.zWhir + 3, DagReg.zWhir + 4,
   eqSucc3, eqRest]

/-- Canonical `SPoly` for `eqPiB` with atoms `(eqSucc3 = var 6, eqRest = var 7)`. -/
private def pbSPoly : SPoly :=
  let evenF := ((1 - SPoly.var 2) * SPoly.var 5) * SPoly.var 6
  let oddF := (SPoly.var 2 * (1 - SPoly.var 5)) * SPoly.var 7
  evenF * rotP1P (SPoly.var 0) (SPoly.var 1) (SPoly.var 3) (SPoly.var 4) +
  oddF * rotM1P (SPoly.var 0) (SPoly.var 1) (SPoly.var 3) (SPoly.var 4)

/-- Canonical `SPoly` for `eqPiD` with atoms `(eqSucc3 = var 6, eqRest = var 7)`. -/
private def pdSPoly : SPoly :=
  let evenF := ((1 - SPoly.var 2) * SPoly.var 5) * SPoly.var 6
  let oddF := (SPoly.var 2 * (1 - SPoly.var 5)) * SPoly.var 7
  evenF * rotM1P (SPoly.var 0) (SPoly.var 1) (SPoly.var 3) (SPoly.var 4) +
  oddF * rotP1P (SPoly.var 0) (SPoly.var 1) (SPoly.var 3) (SPoly.var 4)

/-- Atom list for `(pb, pd)` at the boundary `m = 5` (where `eqSucc3 = 0, eqRest = 1`). -/
private def pbPdZeroAtomRegs : List Nat :=
  [DagReg.zHi, DagReg.zHi + 1, DagReg.zHi + 2,
   DagReg.zWhir + 2, DagReg.zWhir + 3, DagReg.zWhir + 4]

private def pbSPolyZero : SPoly :=
  (SPoly.var 2 * (1 - SPoly.var 5)) *
    rotM1P (SPoly.var 0) (SPoly.var 1) (SPoly.var 3) (SPoly.var 4)

private def pdSPolyZero : SPoly :=
  (SPoly.var 2 * (1 - SPoly.var 5)) *
    rotP1P (SPoly.var 0) (SPoly.var 1) (SPoly.var 3) (SPoly.var 4)

/-- Atom list for final shift weights `(wA, wB, wS)`:
`[b0, b1, muA, muB, muC, muD, wC, pa, pb, pc, pd]`. -/
private def finalWeightAtomRegs (wC pa pb pc pd : Nat) : List Nat :=
  [DagReg.zWhir, DagReg.zWhir + 1,
   DagReg.muA, DagReg.muB, DagReg.muC, DagReg.muD,
   wC, pa, pb, pc, pd]

/-- Canonical `SPoly` for `wA = baseW + muA * (1 - b0) * b1 * pa + muB * b0 * b1 * pb` (4 monomials). -/
private def wASPoly : SPoly :=
  let eqB2 := (1 - SPoly.var 0) * SPoly.var 1
  let eqB3 := SPoly.var 0 * SPoly.var 1
  (SPoly.var 6 + SPoly.var 2 * (eqB2 * SPoly.var 7)) + SPoly.var 3 * (eqB3 * SPoly.var 8)

/-- Canonical `SPoly` for `wB = baseW + muC * (1 - b0) * b1 * pc + muD * b0 * b1 * pd` (4 monomials). -/
private def wBSPoly : SPoly :=
  let eqB2 := (1 - SPoly.var 0) * SPoly.var 1
  let eqB3 := SPoly.var 0 * SPoly.var 1
  (SPoly.var 6 + SPoly.var 4 * (eqB2 * SPoly.var 9)) + SPoly.var 5 * (eqB3 * SPoly.var 10)

/-- Canonical `SPoly` for `wS = baseW + b0 * b1 * (muA*pa + muB*pb + muC*pc + muD*pd)` (5 monomials). -/
private def wSSPoly : SPoly :=
  let eqB3 := SPoly.var 0 * SPoly.var 1
  let sel := (SPoly.var 2 * SPoly.var 7 + SPoly.var 3 * SPoly.var 8) +
    (SPoly.var 4 * SPoly.var 9 + SPoly.var 5 * SPoly.var 10)
  SPoly.var 6 + eqB3 * sel

/-! ## 5. Modular `ShiftWitness` Producer, Certified Validator, and `checkShiftWeights_sound` -/

/-- Untrusted intermediate register witness for `checkShiftWeights`. -/
structure ShiftWitness where
  eqCur   : Nat
  eqRest  : Nat
  eqSucc2 : Nat
  eqSucc3 : Nat
  pa      : Nat
  pb      : Nat
  pc      : Nat
  pd      : Nat
  deriving DecidableEq, Repr

/-- Extract `(pa, pb, pc, pd)` from a peeled `selShift` linear chain by matching `muA..muD`. -/
private def extractMuFactors (idx : DagIndex) (terms : List LinTerm) :
    Option (Nat × Nat × Nat × Nat) := Id.run do
  let mut pa : Option Nat := none
  let mut pb : Option Nat := none
  let mut pc : Option Nat := none
  let mut pd : Option Nat := none
  for t in terms do
    match t.toProd? idx with
    | none => pure ()
    | some (a, b) =>
      if idx.reads a DagReg.muA then pa := some b
      else if idx.reads b DagReg.muA then pa := some a
      else if idx.reads a DagReg.muB then pb := some b
      else if idx.reads b DagReg.muB then pb := some a
      else if idx.reads a DagReg.muC then pc := some b
      else if idx.reads b DagReg.muC then pc := some a
      else if idx.reads a DagReg.muD then pd := some b
      else if idx.reads b DagReg.muD then pd := some a
  match pa, pb, pc, pd with
  | some ra, some rb, some rc, some rd => some (ra, rb, rc, rd)
  | _, _, _, _ => none

/-- Scan candidate factors of `pb` to extract `(eqSucc3, eqRest)`. -/
private def extractPbFactors (idx : DagIndex) (pb : Nat) : Option (Nat × Nat) := do
  let (t1, t2) ← peelAddPair idx pb
  let (a1, b1) ← t1.toProd? idx
  let (a2, b2) ← t2.toProd? idx
  let cands : List Nat := [a1, b1, a2, b2]
  let mut eqSucc3 : Option Nat := none
  let mut eqRest : Option Nat := none
  for f in cands do
    match peelMul idx f with
    | none => pure ()
    | some (x, y) =>
      if checkSucc1 idx (DagReg.zHi + 2) (DagReg.zWhir + 4) x then
        eqSucc3 := some y
      else if checkSucc1 idx (DagReg.zHi + 2) (DagReg.zWhir + 4) y then
        eqSucc3 := some x
      else if checkPrefBase idx (DagReg.zHi + 2) (DagReg.zWhir + 4) x then
        eqRest := some y
      else if checkPrefBase idx (DagReg.zHi + 2) (DagReg.zWhir + 4) y then
        eqRest := some x
  match eqSucc3, eqRest with
  | some s3, some er => some (s3, er)
  | _, _ => none

/-- Untrusted O(m) witness producer locating `(eqCur, eqRest, eqSucc2, eqSucc3, pa, pb, pc, pd)`
from `(wC, wS)`. -/
private def findShiftWitness (idx : DagIndex) (m wC wS : Nat) : Option ShiftWitness := do
  -- 1. Locate `eqCur` from `wC = eqBankCur * eqCur`.
  let (cu, cv) ← peelMul idx wC
  let eqCur ←
    if checkEqEvalAny idx DagReg.zHi (DagReg.zWhir + 2) (m - 2) cv then some cv
    else if checkEqEvalAny idx DagReg.zHi (DagReg.zWhir + 2) (m - 2) cu then some cu
    else none
  -- 2. Locate `(pa, pb, pc, pd)` from `wS = baseW + bank3 * (muA*pa + muB*pb + muC*pc + muD*pd)`.
  let (st1, st2) ← peelAddPair idx wS
  let shiftProd ←
    match st1, st2 with
    | .reg r1, _ => if idx.reads r1 wC then some st2 else some st1
    | _, .reg r2 => if idx.reads r2 wC then some st1 else some st2
    | _, _ => none
  let (f1, f2) ← shiftProd.toProd? idx
  let (pa, pb, pc, pd) ←
    match extractMuFactors idx (peelLinearChain idx (fun _ => false) 16 f2) with
    | some res => some res
    | none => extractMuFactors idx (peelLinearChain idx (fun _ => false) 16 f1)
  -- 3. Locate `eqSucc2` from `pa = eqBit(zHi[0], xHi[0]) * eqBit(zHi[1], xHi[1]) * eqSucc2`.
  let (pu, pv) ← peelMul idx pa
  let eqSucc2 ←
    if checkEqEvalAny idx DagReg.zHi (DagReg.zWhir + 2) 2 pu then some pv
    else if checkEqEvalAny idx DagReg.zHi (DagReg.zWhir + 2) 2 pv then some pu
    else none
  -- 4. Locate `(eqSucc3, eqRest)` from `pb` (for `m ≥ 6`; trivial at `m = 5`).
  if m == 5 then
    some { eqCur, eqRest := 0, eqSucc2, eqSucc3 := 0, pa, pb, pc, pd }
  else
    let (eqSucc3, eqRest) ← extractPbFactors idx pb
    some { eqCur, eqRest, eqSucc2, eqSucc3, pa, pb, pc, pd }

/-- Certified O(m) validator checking a `ShiftWitness` against `evalShiftBatchWeights`. -/
def verifyShiftWitness (idx : DagIndex) (m wA wB wS wC : Nat) (w : ShiftWitness) : Bool :=
  checkEqEvalAny idx DagReg.zHi (DagReg.zWhir + 2) (m - 2) w.eqCur &&
  checkEqSucc idx (DagReg.zWhir + 4) (DagReg.zHi + 2) (m - 4) w.eqSucc2 &&
  checkDagSPolyEq idx (atomsOfList (baseWAtomRegs w.eqCur)) 20 wC baseWSPoly &&
  checkDagSPolyEqList idx (atomsOfList (paPcAtomRegs w.eqSucc2)) 20
    [(w.pa, paSPoly), (w.pc, pcSPoly)] &&
  (if m == 5 then
    checkDagSPolyEqList idx (atomsOfList pbPdZeroAtomRegs) 24
      [(w.pb, pbSPolyZero), (w.pd, pdSPolyZero)]
   else
    checkEqEvalAny idx (DagReg.zHi + 3) (DagReg.zWhir + 5) (m - 5) w.eqRest &&
    checkEqSucc idx (DagReg.zWhir + 5) (DagReg.zHi + 3) (m - 5) w.eqSucc3 &&
    checkDagSPolyEqList idx (atomsOfList (pbPdAtomRegs w.eqSucc3 w.eqRest)) 24
      [(w.pb, pbSPoly), (w.pd, pdSPoly)]) &&
  checkDagSPolyEqList idx (atomsOfList (finalWeightAtomRegs wC w.pa w.pb w.pc w.pd)) 20
    [(wA, wASPoly), (wB, wBSPoly), (wS, wSSPoly)]

/-- O(m) certified checker verifying that DAG registers `(wA, wB, wS, wC)` compute
`Hop4Air.evalShiftBatchWeights` for inner dimension `m ≥ 5`. -/
def checkShiftWeights (m wA wB wS wC : Nat) (dag : Array DagEntry) : Bool :=
  if m < 5 then false
  else
    let idx := DagIndex.build dag
    match findShiftWitness idx m wC wS with
    | none => false
    | some w => verifyShiftWitness idx m wA wB wS wC w

private theorem verifyShiftWitness_sound {idx : DagIndex} {m wA wB wS wC : Nat}
    {w : ShiftWitness} (hm : 5 ≤ m)
    {regs : Nat → GoldilocksExt5}
    (hchk : verifyShiftWitness idx m wA wB wS wC w = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    evalShiftBatchWeights
      (regs DagReg.z0) (regs DagReg.z1)
      (regs DagReg.muA) (regs DagReg.muB)
      (regs DagReg.muC) (regs DagReg.muD)
      (Array.ofFn (n := m - 2) fun i => regs (DagReg.zHi + i.val))
      (Array.ofFn (n := m) fun i => regs (DagReg.zWhir + i.val)) =
      some (regs wA, regs wB, regs wS, regs wC) := by
  unfold verifyShiftWitness at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hEqCur, hEqSucc2⟩, hBaseW⟩, hPaPc⟩, hPbPd⟩, hFinal⟩ := hchk
  set zHi : Array GoldilocksExt5 := Array.ofFn (n := m - 2) fun i => regs (DagReg.zHi + i.val)
  set xWhir : Array GoldilocksExt5 := Array.ofFn (n := m) fun i => regs (DagReg.zWhir + i.val)
  set xHi : Array GoldilocksExt5 := Array.ofFn (n := m - 2) fun i => regs (DagReg.zWhir + 2 + i.val)
  have hxWhirSz : xWhir.size = m := by simp [xWhir]
  have hzHiSz : zHi.size = m - 2 := by simp [zHi]
  have hxHiSz : xHi.size = m - 2 := by simp [xHi]
  have hxHiEq : xWhir.extract 2 xWhir.size = xHi := by
    rw [hxWhirSz]
    have h1 := extract_ofFn_eq m 2 (fun i : Fin m => regs (DagReg.zWhir + i.val)) (by omega)
    rw [h1]
    apply Array.ext
    · simp [xHi]
    · intro i hi1 hi2
      rw [Array.getElem_ofFn, Array.getElem_ofFn]
      congr 1; dsimp only; omega
  have hzHiEx2 : zHi.extract 2 zHi.size =
      Array.ofFn (n := m - 4) fun i => regs (DagReg.zHi + 2 + i.val) := by
    rw [hzHiSz]
    have h1 := extract_ofFn_eq (m - 2) 2 (fun i : Fin (m - 2) => regs (DagReg.zHi + i.val))
      (by omega)
    rw [h1]
    apply Array.ext
    · simp; omega
    · intro i hi1 hi2
      rw [Array.getElem_ofFn, Array.getElem_ofFn]
      congr 1; dsimp only; omega
  have hxHiEx2 : xHi.extract 2 xHi.size =
      Array.ofFn (n := m - 4) fun i => regs (DagReg.zWhir + 4 + i.val) := by
    rw [hxHiSz]
    have h1 := extract_ofFn_eq (m - 2) 2 (fun i : Fin (m - 2) => regs (DagReg.zWhir + 2 + i.val))
      (by omega)
    rw [h1]
    apply Array.ext
    · simp; omega
    · intro i hi1 hi2
      rw [Array.getElem_ofFn, Array.getElem_ofFn]
      congr 1; dsimp only; omega
  have hzHiEx3 : zHi.extract 3 zHi.size =
      Array.ofFn (n := m - 5) fun i => regs (DagReg.zHi + 3 + i.val) := by
    rw [hzHiSz]
    have h1 := extract_ofFn_eq (m - 2) 3 (fun i : Fin (m - 2) => regs (DagReg.zHi + i.val))
      (by omega)
    rw [h1]
    apply Array.ext
    · simp; omega
    · intro i hi1 hi2
      rw [Array.getElem_ofFn, Array.getElem_ofFn]
      congr 1; dsimp only; omega
  have hxHiEx3 : xHi.extract 3 xHi.size =
      Array.ofFn (n := m - 5) fun i => regs (DagReg.zWhir + 5 + i.val) := by
    rw [hxHiSz]
    have h1 := extract_ofFn_eq (m - 2) 3 (fun i : Fin (m - 2) => regs (DagReg.zWhir + 2 + i.val))
      (by omega)
    rw [h1]
    apply Array.ext
    · simp; omega
    · intro i hi1 hi2
      rw [Array.getElem_ofFn, Array.getElem_ofFn]
      congr 1; dsimp only; omega
  -- Coordinate lookups on `xWhir`, `zHi`, `xHi`
  have hb0 : xWhir[0]! = regs DagReg.zWhir := by
    simpa [Nat.add_zero] using ofFn_getElem!_eq regs DagReg.zWhir m 0 (by omega)
  have hb1 : xWhir[1]! = regs (DagReg.zWhir + 1) :=
    ofFn_getElem!_eq regs DagReg.zWhir m 1 (by omega)
  have hz0' : zHi[0]! = regs DagReg.zHi := by
    simpa [Nat.add_zero] using ofFn_getElem!_eq regs DagReg.zHi (m - 2) 0 (by omega)
  have hz1' : zHi[1]! = regs (DagReg.zHi + 1) :=
    ofFn_getElem!_eq regs DagReg.zHi (m - 2) 1 (by omega)
  have hz2' : zHi[2]! = regs (DagReg.zHi + 2) :=
    ofFn_getElem!_eq regs DagReg.zHi (m - 2) 2 (by omega)
  have hx0' : xHi[0]! = regs (DagReg.zWhir + 2) := by
    simpa [Nat.add_zero] using ofFn_getElem!_eq regs (DagReg.zWhir + 2) (m - 2) 0 (by omega)
  have hx1' : xHi[1]! = regs (DagReg.zWhir + 3) :=
    ofFn_getElem!_eq regs (DagReg.zWhir + 2) (m - 2) 1 (by omega)
  have hx2' : xHi[2]! = regs (DagReg.zWhir + 4) :=
    ofFn_getElem!_eq regs (DagReg.zWhir + 2) (m - 2) 2 (by omega)
  -- 1. `eqCur` and `wC = baseW`
  obtain ⟨vEqCur, hvEqCur, hRegEqCur⟩ := checkEqEvalAny_sound hEqCur hs
  have hBaseW_eq : regs wC =
      ((eqBit (regs DagReg.z0) (regs DagReg.zWhir)).mul
        (eqBit (regs DagReg.z1) (regs (DagReg.zWhir + 1)))).mul vEqCur := by
    have h1 := checkDagSPolyEq_sound hBaseW hs (atomsOfList_sound regs (baseWAtomRegs w.eqCur))
    apply toModel_injective
    rw [h1]
    simp only [baseWSPoly, SPoly.eval_mul_inst, eval_eqBitP, SPoly.eval_var,
      envOfList, baseWAtomRegs, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [ext5_toModel_mul, ext5_toModel_mul, eqBit_toModel, eqBit_toModel, hRegEqCur]
  -- 2. `eqSucc2`, `pa = eqPiA zHi xHi`, `pc = eqPiC zHi xHi`
  have hEqSucc2_eq : regs w.eqSucc2 = eqSucc (xHi.extract 2 xHi.size) (zHi.extract 2 zHi.size) := by
    rw [hxHiEx2, hzHiEx2]
    exact checkEqSucc_sound hEqSucc2 hs
  have hPaPcAll := checkDagSPolyEqList_sound hPaPc hs (atomsOfList_sound regs (paPcAtomRegs w.eqSucc2))
  have hGuardPi : (zHi.size < 3 || xHi.size != zHi.size) = false := by
    simp [hzHiSz, hxHiSz]; omega
  have hPa_eq : regs w.pa = eqPiA zHi xHi := by
    have h1 := hPaPcAll (w.pa, paSPoly) (by simp)
    apply toModel_injective
    rw [h1]
    unfold eqPiA
    simp only [hGuardPi, Bool.false_eq_true, ↓reduceIte, hz0', hz1', hx0', hx1',
      paSPoly, SPoly.eval_mul_inst, eval_eqBitP, SPoly.eval_var,
      envOfList, paPcAtomRegs, List.getElem?_cons_zero, List.getElem?_cons_succ,
      ext5_toModel_mul, eqBit_toModel, hEqSucc2_eq]
  have hPc_eq : regs w.pc = eqPiC zHi xHi := by
    have h1 := hPaPcAll (w.pc, pcSPoly) (by simp)
    apply toModel_injective
    rw [h1]
    unfold eqPiC
    simp only [hGuardPi, Bool.false_eq_true, ↓reduceIte, hz0', hz1', hx0', hx1',
      pcSPoly, SPoly.eval_mul_inst, SPoly.eval_sub_inst, SPoly.eval_one_inst,
      eval_eqBitP, SPoly.eval_var,
      envOfList, paPcAtomRegs, List.getElem?_cons_zero, List.getElem?_cons_succ,
      ext5_toModel_mul, eqBit_toModel, ext5_toModel_sub, ext5_toModel_one, hEqSucc2_eq]
  -- 3. `pb = eqPiB zHi xHi` and `pd = eqPiD zHi xHi`
  have hPbPd_eq : regs w.pb = eqPiB zHi xHi ∧ regs w.pd = eqPiD zHi xHi := by
    by_cases hm5 : m = 5
    · have hm5b : (m == 5) = true := beq_iff_eq.mpr hm5
      simp only [hm5b, ↓reduceIte] at hPbPd
      have hAll := checkDagSPolyEqList_sound hPbPd hs (atomsOfList_sound regs pbPdZeroAtomRegs)
      have hRest0 : m - 5 = 0 := by omega
      have hSucc3_0 : (eqSucc (xHi.extract 3 xHi.size) (zHi.extract 3 zHi.size)).toModel = 0 := by
        rw [hxHiEx3, hzHiEx3, eqSucc_ofFn_toModel, hRest0]; rfl
      have hEqRest_1 : (eqEval (zHi.extract 3 zHi.size) (xHi.extract 3 xHi.size)).getD
          GoldilocksExt5.zero = GoldilocksExt5.one := by
        rw [hzHiEx3, hxHiEx3, eqEval_ofFn_eq_eqProdExt5, hRest0]; rfl
      have hv0 : (SPoly.var 0).eval (envOfList regs pbPdZeroAtomRegs) = (regs DagReg.zHi).toModel := by
        simp [envOfList, pbPdZeroAtomRegs]
      have hv1 : (SPoly.var 1).eval (envOfList regs pbPdZeroAtomRegs) = (regs (DagReg.zHi + 1)).toModel := by
        simp [envOfList, pbPdZeroAtomRegs]
      have hv3 : (SPoly.var 3).eval (envOfList regs pbPdZeroAtomRegs) = (regs (DagReg.zWhir + 2)).toModel := by
        simp [envOfList, pbPdZeroAtomRegs]
      have hv4 : (SPoly.var 4).eval (envOfList regs pbPdZeroAtomRegs) = (regs (DagReg.zWhir + 3)).toModel := by
        simp [envOfList, pbPdZeroAtomRegs]
      constructor
      · have h1 := hAll (w.pb, pbSPolyZero) (by simp)
        apply toModel_injective
        rw [h1]
        unfold eqPiB
        simp only [hGuardPi, Bool.false_eq_true, ↓reduceIte, hz0', hz1', hz2', hx0', hx1', hx2',
          hEqRest_1, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one,
          hSucc3_0, mul_zero, zero_mul, zero_add, mul_one]
        unfold pbSPolyZero
        rw [SPoly.eval_mul_inst, SPoly.eval_mul_inst, SPoly.eval_sub_inst, SPoly.eval_one_inst,
          eval_rotM1P hv0 hv1 hv3 hv4]
        simp [envOfList, pbPdZeroAtomRegs]
      · have h1 := hAll (w.pd, pdSPolyZero) (by simp)
        apply toModel_injective
        rw [h1]
        unfold eqPiD
        simp only [hGuardPi, Bool.false_eq_true, ↓reduceIte, hz0', hz1', hz2', hx0', hx1', hx2',
          hEqRest_1, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one,
          hSucc3_0, mul_zero, zero_mul, zero_add, mul_one]
        unfold pdSPolyZero
        rw [SPoly.eval_mul_inst, SPoly.eval_mul_inst, SPoly.eval_sub_inst, SPoly.eval_one_inst,
          eval_rotP1P hv0 hv1 hv3 hv4]
        simp [envOfList, pbPdZeroAtomRegs]
    · have hm5b : (m == 5) = false := beq_false_of_ne hm5
      simp only [hm5b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hPbPd
      obtain ⟨⟨hEqRest, hEqSucc3⟩, hPbPdList⟩ := hPbPd
      obtain ⟨vRest, hvRest, hRegRest⟩ := checkEqEvalAny_sound hEqRest hs
      have hEqRest_eq : (eqEval (zHi.extract 3 zHi.size) (xHi.extract 3 xHi.size)).getD
          GoldilocksExt5.zero = regs w.eqRest := by
        rw [hzHiEx3, hxHiEx3, hvRest, hRegRest]; rfl
      have hEqSucc3_eq : regs w.eqSucc3 =
          eqSucc (xHi.extract 3 xHi.size) (zHi.extract 3 zHi.size) := by
        rw [hxHiEx3, hzHiEx3]
        exact checkEqSucc_sound hEqSucc3 hs
      have hAll := checkDagSPolyEqList_sound hPbPdList hs
        (atomsOfList_sound regs (pbPdAtomRegs w.eqSucc3 w.eqRest))
      have hv0 : (SPoly.var 0).eval (envOfList regs (pbPdAtomRegs w.eqSucc3 w.eqRest)) =
          (regs DagReg.zHi).toModel := by simp [envOfList, pbPdAtomRegs]
      have hv1 : (SPoly.var 1).eval (envOfList regs (pbPdAtomRegs w.eqSucc3 w.eqRest)) =
          (regs (DagReg.zHi + 1)).toModel := by simp [envOfList, pbPdAtomRegs]
      have hv3 : (SPoly.var 3).eval (envOfList regs (pbPdAtomRegs w.eqSucc3 w.eqRest)) =
          (regs (DagReg.zWhir + 2)).toModel := by simp [envOfList, pbPdAtomRegs]
      have hv4 : (SPoly.var 4).eval (envOfList regs (pbPdAtomRegs w.eqSucc3 w.eqRest)) =
          (regs (DagReg.zWhir + 3)).toModel := by simp [envOfList, pbPdAtomRegs]
      constructor
      · have h1 := hAll (w.pb, pbSPoly) (by simp)
        apply toModel_injective
        rw [h1]
        unfold eqPiB
        simp only [hGuardPi, Bool.false_eq_true, ↓reduceIte, hz0', hz1', hz2', hx0', hx1', hx2',
          hEqRest_eq, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one,
          ← hEqSucc3_eq]
        unfold pbSPoly
        rw [SPoly.eval_add_inst, SPoly.eval_mul_inst, SPoly.eval_mul_inst,
          SPoly.eval_mul_inst, SPoly.eval_mul_inst, SPoly.eval_mul_inst, SPoly.eval_mul_inst,
          SPoly.eval_sub_inst, SPoly.eval_sub_inst, SPoly.eval_one_inst,
          eval_rotP1P hv0 hv1 hv3 hv4, eval_rotM1P hv0 hv1 hv3 hv4]
        simp [envOfList, pbPdAtomRegs]
      · have h1 := hAll (w.pd, pdSPoly) (by simp)
        apply toModel_injective
        rw [h1]
        unfold eqPiD
        simp only [hGuardPi, Bool.false_eq_true, ↓reduceIte, hz0', hz1', hz2', hx0', hx1', hx2',
          hEqRest_eq, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one,
          ← hEqSucc3_eq]
        unfold pdSPoly
        rw [SPoly.eval_add_inst, SPoly.eval_mul_inst, SPoly.eval_mul_inst,
          SPoly.eval_mul_inst, SPoly.eval_mul_inst, SPoly.eval_mul_inst, SPoly.eval_mul_inst,
          SPoly.eval_sub_inst, SPoly.eval_sub_inst, SPoly.eval_one_inst,
          eval_rotM1P hv0 hv1 hv3 hv4, eval_rotP1P hv0 hv1 hv3 hv4]
        simp [envOfList, pbPdAtomRegs]
  -- 4. Combine `(wC, pa, pb, pc, pd)` into `(wA, wB, wS, wC)` and unfold `evalShiftBatchWeights`
  have hFinAll := checkDagSPolyEqList_sound hFinal hs
    (atomsOfList_sound regs (finalWeightAtomRegs wC w.pa w.pb w.pc w.pd))
  have hGuardOuter : (xWhir.size < 2 || zHi.size + 2 != xWhir.size) = false := by
    simp [hxWhirSz, hzHiSz]; omega
  unfold evalShiftBatchWeights
  simp only [hGuardOuter, Bool.false_eq_true, ↓reduceIte, hxHiEq, hb0, hb1]
  change (eqEval zHi xHi).bind _ = _
  rw [hvEqCur]
  simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, hBaseW_eq.symm⟩
  · have h1 := hFinAll (wA, wASPoly) (by simp)
    apply toModel_injective
    rw [h1, ← hBaseW_eq, ← hPa_eq, ← hPbPd_eq.1]
    simp only [wASPoly, SPoly.eval_add_inst, SPoly.eval_mul_inst, SPoly.eval_sub_inst,
      SPoly.eval_one_inst, SPoly.eval_var, envOfList, finalWeightAtomRegs,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one]
  · have h1 := hFinAll (wB, wBSPoly) (by simp)
    apply toModel_injective
    rw [h1, ← hBaseW_eq, ← hPc_eq, ← hPbPd_eq.2]
    simp only [wBSPoly, SPoly.eval_add_inst, SPoly.eval_mul_inst, SPoly.eval_sub_inst,
      SPoly.eval_one_inst, SPoly.eval_var, envOfList, finalWeightAtomRegs,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one]
  · have h1 := hFinAll (wS, wSSPoly) (by simp)
    apply toModel_injective
    rw [h1, ← hBaseW_eq, ← hPa_eq, ← hPbPd_eq.1, ← hPc_eq, ← hPbPd_eq.2]
    simp only [wSSPoly, SPoly.eval_add_inst, SPoly.eval_mul_inst, SPoly.eval_var,
      envOfList, finalWeightAtomRegs, List.getElem?_cons_zero, List.getElem?_cons_succ,
      ext5_toModel_add, ext5_toModel_mul]

/-- Soundness of `checkShiftWeights`: if the O(m) static checker accepts `(wA, wB, wS, wC)` for
`m ≥ 5`, then every satisfying assignment `regs` computes `Hop4Air.evalShiftBatchWeights`
exactly at `(regs wA, regs wB, regs wS, regs wC)`. -/
theorem checkShiftWeights_sound {m wA wB wS wC : Nat} (hm : 5 ≤ m)
    {dag : Array DagEntry} {regs : Nat → GoldilocksExt5}
    (hchk : checkShiftWeights m wA wB wS wC dag = true)
    (hs : WhirVerSchedule.DagSatisfied dag regs) :
    evalShiftBatchWeights
      (regs DagReg.z0) (regs DagReg.z1)
      (regs DagReg.muA) (regs DagReg.muB)
      (regs DagReg.muC) (regs DagReg.muD)
      (Array.ofFn (n := m - 2) fun i => regs (DagReg.zHi + i.val))
      (Array.ofFn (n := m) fun i => regs (DagReg.zWhir + i.val)) =
      some (regs wA, regs wB, regs wS, regs wC) := by
  unfold checkShiftWeights at hchk
  have hnotlt : ¬ m < 5 := by omega
  simp only [hnotlt, ↓reduceIte] at hchk
  cases hf : findShiftWitness (DagIndex.build dag) m wC wS with
  | none => simp [hf] at hchk
  | some w =>
    simp only [hf] at hchk
    exact verifyShiftWitness_sound hm hchk (by simpa [DagIndex.build_dag] using hs)

/-! ## 6. Axiom Audit -/

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkEqSucc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkEqSucc_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkShiftWeights_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkShiftWeights_sound

end Cryptix.CertiWHIR.Exec.DagCheck
