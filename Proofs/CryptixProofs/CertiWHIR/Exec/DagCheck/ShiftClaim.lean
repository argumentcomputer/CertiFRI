import CryptixProofs.CertiWHIR.Exec.DagCheck.Core

/-!
# Certified Static DAG Checker for `OUT_SHIFT_CLAIM` (`DagReg.outShiftClaim = 354`)

Zero-`sorry`, zero-custom-axiom static checker verifying that register `DagReg.outShiftClaim`
of a compiled `WhirVerDag` (`Array DagEntry`) computes `Hop4Air.shiftBatchInitialClaim`
over `{flat120+0..119, z0, z1, muA, muB, muC, muD, gammaSh}`:

1. **`checkShiftClaimIdx` / `checkShiftClaim`**: peels the 20-term `gammaSh^c` power-weighted
   sum via `peelPowerSum` and verifies all 20 column terms against their canonical `SPoly`s via
   `checkLinTermsSPolyEq` using a single shared `DagMemo` (so `eq_b[0..3]` and copy gates are
   evaluated once and reused across all 20 columns).
2. **`checkShiftClaimIdx_sound` / `checkShiftClaim_sound`**: proves exact equality in
   `GoldilocksExt5` with `shiftBatchInitialClaim wCur wShift ...` for any `DagSatisfied dag regs`,
   matching `WhirVerDagSpec.hShiftClaim` directly.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.DagCheck

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.WhirVerSchedule

/-! ## 1. Atom Map, Environment & Expected Column `SPoly`s -/

/-- Atom map for `OUT_SHIFT_CLAIM`:
- `DagReg.flat120 + k` (`0 ≤ k < 120`) ↦ variable `k`
- `DagReg.z0` ↦ `120`, `DagReg.z1` ↦ `121`
- `DagReg.muA` ↦ `122`, `DagReg.muB` ↦ `123`, `DagReg.muC` ↦ `124`, `DagReg.muD` ↦ `125`
- `DagReg.gammaSh` ↦ `126`. -/
@[inline] def shiftClaimAtoms (reg : Nat) : Option Nat :=
  if DagReg.flat120 ≤ reg && reg < DagReg.flat120 + 120 then
    some (reg - DagReg.flat120)
  else if reg == DagReg.z0 then some 120
  else if reg == DagReg.z1 then some 121
  else if reg == DagReg.muA then some 122
  else if reg == DagReg.muB then some 123
  else if reg == DagReg.muC then some 124
  else if reg == DagReg.muD then some 125
  else if reg == DagReg.gammaSh then some 126
  else none

/-- `Fp5Model` environment aligned with `shiftClaimAtoms`. -/
noncomputable def shiftClaimEnv (regs : Nat → GoldilocksExt5) (v : Nat) : Fp5Model :=
  if v < 120 then (regs (DagReg.flat120 + v)).toModel
  else if v == 120 then (regs DagReg.z0).toModel
  else if v == 121 then (regs DagReg.z1).toModel
  else if v == 122 then (regs DagReg.muA).toModel
  else if v == 123 then (regs DagReg.muB).toModel
  else if v == 124 then (regs DagReg.muC).toModel
  else if v == 125 then (regs DagReg.muD).toModel
  else (regs DagReg.gammaSh).toModel

private theorem shiftClaimEnv_atoms (regs : Nat → GoldilocksExt5) :
    ∀ reg v, shiftClaimAtoms reg = some v → shiftClaimEnv regs v = (regs reg).toModel := by
  intro reg v h
  unfold shiftClaimAtoms at h
  split_ifs at h with h0 h1 h2 h3 h4 h5 h6 h7
  · cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    have hv : reg - DagReg.flat120 < 120 := by omega
    have hadd : DagReg.flat120 + (reg - DagReg.flat120) = reg := by omega
    simp [shiftClaimEnv, hv, hadd]
  · cases h; have hr : reg = DagReg.z0 := beq_iff_eq.mp h1; subst hr; rfl
  · cases h; have hr : reg = DagReg.z1 := beq_iff_eq.mp h2; subst hr; rfl
  · cases h; have hr : reg = DagReg.muA := beq_iff_eq.mp h3; subst hr; rfl
  · cases h; have hr : reg = DagReg.muB := beq_iff_eq.mp h4; subst hr; rfl
  · cases h; have hr : reg = DagReg.muC := beq_iff_eq.mp h5; subst hr; rfl
  · cases h; have hr : reg = DagReg.muD := beq_iff_eq.mp h6; subst hr; rfl
  · cases h; have hr : reg = DagReg.gammaSh := beq_iff_eq.mp h7; subst hr; rfl

/-- Canonical `SPoly` for column `c` (`0 ≤ c < 20`) of `shiftBatchInitialClaim`:
`foldQuad(w[0][c], w[1][c], w[2][c], w[3][c], z0, z1) + shiftTerm(c)`. -/
def shiftClaimColSPoly (c : Nat) : SPoly :=
  let z0 := SPoly.var 120
  let z1 := SPoly.var 121
  let om0 := SPoly.one - z0
  let om1 := SPoly.one - z1
  let w0 := SPoly.var c
  let w1 := SPoly.var (20 + c)
  let w2 := SPoly.var (40 + c)
  let w3 := SPoly.var (60 + c)
  let cur := (om0 * om1) * w0 + (z0 * om1) * w1 + (om0 * z1) * w2 + (z0 * z1) * w3
  let muA := SPoly.var 122
  let muB := SPoly.var 123
  let muC := SPoly.var 124
  let muD := SPoly.var 125
  if c < 8 then
    cur + muA * SPoly.var (80 + c) + muB * SPoly.var (96 + c)
  else if c < 16 then
    cur + muC * SPoly.var (80 + c) + muD * SPoly.var (96 + c)
  else if c == 16 then
    cur + muA * SPoly.var 112 + muB * SPoly.var 113 + muC * SPoly.var 114 + muD * SPoly.var 115
  else if c == 17 then
    cur + muA * SPoly.var 116 + muB * SPoly.var 117 + muC * SPoly.var 118 + muD * SPoly.var 119
  else
    cur

/-- List of all 20 expected column `SPoly`s `[col_0, ..., col_19]`. -/
def shiftClaimColSPolys : List SPoly :=
  (List.range 20).map shiftClaimColSPoly

/-! ## 2. Executable Checker (`checkShiftClaimIdx`, `checkShiftClaim`) -/

/-- Verify `DagReg.outShiftClaim` against `shiftBatchInitialClaim` using a pre-built `DagIndex`. -/
def checkShiftClaimIdx (idx : DagIndex) : Bool :=
  match peelPowerSum idx DagReg.gammaSh 20 DagReg.outShiftClaim with
  | none => false
  | some terms =>
    checkLinTermsSPolyEq idx shiftClaimAtoms 32 (terms.zip shiftClaimColSPolys)

/-- Verify `DagReg.outShiftClaim` (`354`) in `dag` against `Hop4Air.shiftBatchInitialClaim`. -/
def checkShiftClaim (dag : Array DagEntry) : Bool :=
  checkShiftClaimIdx (DagIndex.build dag)

/-! ## 3. Algebraic Helpers for `powersExt5`, `foldQuad`, `sumRange`, and `shiftBatchInitialClaim` -/

private noncomputable def sumRange (f : Nat → Fp5Model) : Nat → Fp5Model
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_shift (f : Nat → Fp5Model) :
    ∀ (n : Nat), sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n
  | 0 => by simp [sumRange]
  | n + 1 => by
    unfold sumRange
    rw [sumRange_shift f n, add_assoc]

private theorem sumRange_add (f g : Nat → Fp5Model) :
    ∀ (n : Nat), sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => by simp [sumRange]
  | n + 1 => by
    unfold sumRange
    rw [sumRange_add f g n]
    ring

private theorem sumRange_congr {f g : Nat → Fp5Model} :
    ∀ {n : Nat}, (∀ i < n, f i = g i) → sumRange f n = sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
    unfold sumRange
    rw [sumRange_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem sumRange_split (f : Nat → Fp5Model) (a : Nat) :
    ∀ (b : Nat), sumRange f (a + b) = sumRange f a + sumRange (fun i => f (a + i)) b
  | 0 => by simp [sumRange]
  | b + 1 => by
    rw [← Nat.add_assoc, sumRange, sumRange_split f a b, sumRange, add_assoc]

private theorem foldPowerSumGo_eq_sumRange (regs : Nat → GoldilocksExt5) (z : Fp5Model)
    (f : Nat → Fp5Model) :
    ∀ (terms : List LinTerm) (acc : Fp5Model) (off : Nat),
      (∀ i (hi : i < terms.length), terms[i].evalModel regs = f (off + i)) →
      foldPowerSumGo regs z terms acc (z ^ off) =
        acc + sumRange (fun i => z ^ (off + i) * f (off + i)) terms.length
  | [], acc, _, _ => by simp [foldPowerSumGo, sumRange]
  | t :: ts, acc, off, h => by
    unfold foldPowerSumGo
    have h0 : t.evalModel regs = f off := by
      have h' := h 0 (by simp)
      change t.evalModel regs = f (off + 0) at h'
      simpa using h'
    have hrest : ∀ i (hi : i < ts.length), ts[i].evalModel regs = f ((off + 1) + i) := by
      intro i hi
      have h' := h (i + 1) (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'
    rw [h0, ← pow_succ, foldPowerSumGo_eq_sumRange regs z f ts (acc + z ^ off * f off) (off + 1) hrest]
    simp only [List.length_cons]
    rw [sumRange_shift (fun i => z ^ (off + i) * f (off + i)) ts.length]
    have hcong :
        sumRange (fun i => z ^ (off + 1 + i) * f (off + 1 + i)) ts.length =
          sumRange (fun i => z ^ (off + (i + 1)) * f (off + (i + 1))) ts.length := by
      apply sumRange_congr
      intro i _
      have heq : off + 1 + i = off + (i + 1) := by omega
      rw [heq]
    rw [hcong, Nat.add_zero]
    ring

private theorem powersExt5_foldl_spec (α : GoldilocksExt5) :
    ∀ (k : Nat) (out : Array GoldilocksExt5) (cur : GoldilocksExt5),
      cur.toModel = α.toModel ^ out.size →
      (∀ j (hj : j < out.size), (out[j]'hj).toModel = α.toModel ^ j) →
      let res := (List.range k).foldl
        (fun (st : Array GoldilocksExt5 × GoldilocksExt5) _ => (st.1.push st.2, st.2.mul α))
        (out, cur)
      res.1.size = out.size + k ∧
      res.2.toModel = α.toModel ^ (out.size + k) ∧
      (∀ j (hj : j < res.1.size), (res.1[j]'hj).toModel = α.toModel ^ j)
  | 0, out, cur, hcur, hall => ⟨by simp, by simpa using hcur, hall⟩
  | k + 1, out, cur, hcur, hall => by
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := powersExt5_foldl_spec α k out cur hcur hall
    dsimp only at ih
    obtain ⟨hsz, hcur', hall'⟩ := ih
    refine ⟨by simp [hsz, Nat.add_assoc], ?_, ?_⟩
    · rw [ext5_toModel_mul, hcur', ← pow_succ, Nat.add_assoc]
    · intro j hj
      rw [Array.size_push] at hj
      by_cases hlt : j < ((List.range k).foldl
          (fun (st : Array GoldilocksExt5 × GoldilocksExt5) _ => (st.1.push st.2, st.2.mul α))
          (out, cur)).1.size
      · rw [Array.getElem_push_lt hlt]
        exact hall' j hlt
      · have heq : j = ((List.range k).foldl
            (fun (st : Array GoldilocksExt5 × GoldilocksExt5) _ => (st.1.push st.2, st.2.mul α))
            (out, cur)).1.size := by omega
        subst heq
        rw [Array.getElem_push_eq, hcur', hsz]

private theorem powersExt5_spec (α : GoldilocksExt5) (len : Nat) :
    (powersExt5 α len).size = len ∧
    ∀ i < len, ((powersExt5 α len)[i]!).toModel = α.toModel ^ i := by
  unfold powersExt5
  change let res := Id.run do
      let mut out := Array.mkEmpty len
      let mut cur := GoldilocksExt5.one
      for _ in [0:len] do
        out := out.push cur
        cur := cur.mul α
      return out
    res.size = len ∧ ∀ i < len, (res[i]!).toModel = α.toModel ^ i
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  simp only [Bind.bind, Pure.pure, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, ← List.range_eq_range']
  have hspec := powersExt5_foldl_spec α len (Array.mkEmpty len) GoldilocksExt5.one
    (by simp [ext5_toModel_one]) (fun j hj => by simp at hj)
  dsimp only at hspec
  obtain ⟨hsz, _, hall⟩ := hspec
  have hsz0 : (Array.mkEmpty (α := GoldilocksExt5) len).size = 0 := by simp
  rw [hsz0, Nat.zero_add] at hsz
  refine ⟨hsz, fun i hi => ?_⟩
  rw [getElem!_pos _ i (by omega)]
  exact hall i (by omega)

private theorem foldl_add_toModel {α : Type} (f : α → GoldilocksExt5) :
    ∀ (l : List α) (acc : GoldilocksExt5),
      (l.foldl (fun a x => a.add (f x)) acc).toModel =
        acc.toModel + (l.map fun x => (f x).toModel).sum
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons,
      foldl_add_toModel f xs (acc.add (f x)), ext5_toModel_add]
    ring

private theorem foldl_add2_toModel {α : Type} (f1 f2 : α → GoldilocksExt5) :
    ∀ (l : List α) (acc : GoldilocksExt5),
      (l.foldl (fun a x => (a.add (f1 x)).add (f2 x)) acc).toModel =
        acc.toModel + (l.map fun x => (f1 x).toModel + (f2 x).toModel).sum
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons,
      foldl_add2_toModel f1 f2 xs ((acc.add (f1 x)).add (f2 x)), ext5_toModel_add]
    ring

private theorem list_range_map_sum (g : Nat → Fp5Model) :
    ∀ (n : Nat), ((List.range n).map g).sum = sumRange g n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, list_range_map_sum g n, sumRange]

private theorem list_map_val_finRange :
    ∀ (n : Nat), (List.finRange n).map Fin.val = List.range n
  | 0 => rfl
  | n + 1 => by
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
      List.range_succ]
    have hcomp : (Fin.val : Fin (n + 1) → Nat) ∘ Fin.castSucc = (Fin.val : Fin n → Nat) := rfl
    rw [hcomp, list_map_val_finRange n]
    rfl

private theorem list_finRange_map_sum {n : Nat} (f : Fin n → Fp5Model) (g : Nat → Fp5Model)
    (h : ∀ i : Fin n, f i = g i.val) :
    ((List.finRange n).map f).sum = sumRange g n := by
  have h1 : (List.finRange n).map f = (List.finRange n).map (g ∘ Fin.val) :=
    List.map_congr_left fun i _ => h i
  rw [h1, ← List.map_map, list_map_val_finRange, list_range_map_sum]

private theorem foldQuad_toModel (v0 v1 v2 v3 b0 b1 : GoldilocksExt5) :
    (foldQuad v0 v1 v2 v3 b0 b1).toModel =
      (1 - b0.toModel) * (1 - b1.toModel) * v0.toModel +
      b0.toModel * (1 - b1.toModel) * v1.toModel +
      (1 - b0.toModel) * b1.toModel * v2.toModel +
      b0.toModel * b1.toModel * v3.toModel := by
  unfold foldQuad foldPair
  simp only [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one]
  ring

private theorem w120_extract_getElem! (regs : Nat → GoldilocksExt5) (a b k : Nat)
    (hb : b ≤ 120) (hk : k < b - a) :
    ((Array.ofFn (n := 120) fun i => regs (DagReg.flat120 + i.val)).extract a b)[k]! =
      regs (DagReg.flat120 + (a + k)) := by
  have hsz : ((Array.ofFn (n := 120) fun i => regs (DagReg.flat120 + i.val)).extract a b).size =
      b - a := by
    rw [Array.size_extract, Array.size_ofFn]
    omega
  rw [getElem!_pos _ k (by omega), Array.getElem_extract, Array.getElem_ofFn]

private theorem shiftClaimColSPoly_eval (regs : Nat → GoldilocksExt5)
    (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5)
    (hwCur : ∀ (b : Fin 4) (c : Fin 20), wCur b c = regs (DagReg.flat120 + (20 * b.val + c.val)))
    (hwA : ∀ j : Fin 8, wShift.aIn j = regs (DagReg.flat120 + (80 + j.val)))
    (hwC : ∀ j : Fin 8, wShift.cIn j = regs (DagReg.flat120 + (88 + j.val)))
    (hwB : ∀ j : Fin 8, wShift.bIn j = regs (DagReg.flat120 + (96 + j.val)))
    (hwD : ∀ j : Fin 8, wShift.dIn j = regs (DagReg.flat120 + (104 + j.val)))
    (hwSG : ∀ r : Fin 4, wShift.sGPrev r = regs (DagReg.flat120 + (112 + r.val)))
    (hwSBI : ∀ r : Fin 4, wShift.sBInitPrev r = regs (DagReg.flat120 + (116 + r.val)))
    (c : Nat) (hc : c < 20) :
    (shiftClaimColSPoly c).eval (shiftClaimEnv regs) =
      (foldQuad (wCur 0 ⟨c, hc⟩) (wCur 1 ⟨c, hc⟩) (wCur 2 ⟨c, hc⟩) (wCur 3 ⟨c, hc⟩)
        (regs DagReg.z0) (regs DagReg.z1)).toModel +
      (if h8 : c < 8 then
          (regs DagReg.muA).toModel * (wShift.aIn ⟨c, h8⟩).toModel +
          (regs DagReg.muB).toModel * (wShift.bIn ⟨c, h8⟩).toModel
       else if h16 : c < 16 then
          (regs DagReg.muC).toModel * (wShift.cIn ⟨c - 8, by omega⟩).toModel +
          (regs DagReg.muD).toModel * (wShift.dIn ⟨c - 8, by omega⟩).toModel
       else if c == 16 then
          (regs DagReg.muA).toModel * (wShift.sGPrev 0).toModel +
          (regs DagReg.muB).toModel * (wShift.sGPrev 1).toModel +
          (regs DagReg.muC).toModel * (wShift.sGPrev 2).toModel +
          (regs DagReg.muD).toModel * (wShift.sGPrev 3).toModel
       else if c == 17 then
          (regs DagReg.muA).toModel * (wShift.sBInitPrev 0).toModel +
          (regs DagReg.muB).toModel * (wShift.sBInitPrev 1).toModel +
          (regs DagReg.muC).toModel * (wShift.sBInitPrev 2).toModel +
          (regs DagReg.muD).toModel * (wShift.sBInitPrev 3).toModel
       else 0) := by
  have hev : ∀ k < 120, shiftClaimEnv regs k = (regs (DagReg.flat120 + k)).toModel := by
    intro k hk; simp [shiftClaimEnv, hk]
  have hz0 : shiftClaimEnv regs 120 = (regs DagReg.z0).toModel := rfl
  have hz1 : shiftClaimEnv regs 121 = (regs DagReg.z1).toModel := rfl
  have hmA : shiftClaimEnv regs 122 = (regs DagReg.muA).toModel := rfl
  have hmB : shiftClaimEnv regs 123 = (regs DagReg.muB).toModel := rfl
  have hmC : shiftClaimEnv regs 124 = (regs DagReg.muC).toModel := rfl
  have hmD : shiftClaimEnv regs 125 = (regs DagReg.muD).toModel := rfl
  have hcur :
      (((SPoly.one - SPoly.var 120) * (SPoly.one - SPoly.var 121)) * SPoly.var c +
       (SPoly.var 120 * (SPoly.one - SPoly.var 121)) * SPoly.var (20 + c) +
       ((SPoly.one - SPoly.var 120) * SPoly.var 121) * SPoly.var (40 + c) +
       (SPoly.var 120 * SPoly.var 121) * SPoly.var (60 + c)).eval (shiftClaimEnv regs) =
      (foldQuad (wCur 0 ⟨c, hc⟩) (wCur 1 ⟨c, hc⟩) (wCur 2 ⟨c, hc⟩) (wCur 3 ⟨c, hc⟩)
        (regs DagReg.z0) (regs DagReg.z1)).toModel := by
    have hb0 : 20 * (0 : Fin 4).val + c = c := by
      change 20 * 0 + c = c; omega
    have hb1 : 20 * (1 : Fin 4).val + c = 20 + c := by
      change 20 * 1 + c = 20 + c; omega
    have hb2 : 20 * (2 : Fin 4).val + c = 40 + c := by
      change 20 * 2 + c = 40 + c; omega
    have hb3 : 20 * (3 : Fin 4).val + c = 60 + c := by
      change 20 * 3 + c = 60 + c; omega
    simp only [SPoly.eval_add_inst, SPoly.eval_mul_inst, SPoly.eval_sub_inst,
      SPoly.eval_one, SPoly.eval_var, hz0, hz1,
      hev c (by omega), hev (20 + c) (by omega), hev (40 + c) (by omega), hev (60 + c) (by omega),
      foldQuad_toModel, hwCur, hb0, hb1, hb2, hb3]
  have hf0 : (0 : Fin 4).val = 0 := rfl
  have hf1 : (1 : Fin 4).val = 1 := rfl
  have hf2 : (2 : Fin 4).val = 2 := rfl
  have hf3 : (3 : Fin 4).val = 3 := rfl
  unfold shiftClaimColSPoly
  dsimp only
  by_cases h8 : c < 8
  · simp only [h8, ↓reduceIte, ↓reduceDIte, SPoly.eval_add_inst, SPoly.eval_mul_inst,
      SPoly.eval_var, hcur, hmA, hmB, hev (80 + c) (by omega), hev (96 + c) (by omega),
      hwA, hwB]
    ring
  · by_cases h16 : c < 16
    · have hc1 : 80 + c = 88 + (c - 8) := by omega
      have hc2 : 96 + c = 104 + (c - 8) := by omega
      simp only [h8, h16, ↓reduceIte, ↓reduceDIte, SPoly.eval_add_inst, SPoly.eval_mul_inst,
        SPoly.eval_var, hcur, hmC, hmD, hev (80 + c) (by omega), hev (96 + c) (by omega),
        hwC, hwD, ← hc1, ← hc2]
      ring
    · cases h16eq : (c == 16) with
      | true =>
        simp only [h8, h16, ↓reduceIte, ↓reduceDIte, SPoly.eval_add_inst, SPoly.eval_mul_inst,
          SPoly.eval_var, hcur, hmA, hmB, hmC, hmD,
          hev 112 (by omega), hev 113 (by omega), hev 114 (by omega), hev 115 (by omega),
          hwSG, hf0, hf1, hf2, hf3]
        ring
      | false =>
        cases h17eq : (c == 17) with
        | true =>
          simp only [h8, h16, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
            SPoly.eval_add_inst, SPoly.eval_mul_inst, SPoly.eval_var, hcur, hmA, hmB, hmC, hmD,
            hev 116 (by omega), hev 117 (by omega), hev 118 (by omega), hev 119 (by omega),
            hwSBI, hf0, hf1, hf2, hf3]
          ring
        | false =>
          simp only [h8, h16, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hcur, add_zero]

/-! ## 4. Main Soundness Theorems (`checkShiftClaimIdx_sound`, `checkShiftClaim_sound`) -/

/-- Soundness of `checkShiftClaimIdx`: any `DagSatisfied idx.dag regs` satisfying
`checkShiftClaimIdx idx = true` computes exact `Hop4Air.shiftBatchInitialClaim` at
`DagReg.outShiftClaim`. -/
theorem checkShiftClaimIdx_sound {idx : DagIndex} {regs : Nat → GoldilocksExt5}
    (hchk : checkShiftClaimIdx idx = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    let w120 := Array.ofFn (n := 120) fun i => regs (DagReg.flat120 + i.val)
    ∀ (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5),
      macroRowOfArray (w120.extract 0 80) = some wCur →
      shiftInOfArray (w120.extract 80 120) = some wShift →
      regs DagReg.outShiftClaim =
        shiftBatchInitialClaim wCur wShift
          (regs DagReg.z0) (regs DagReg.z1)
          (regs DagReg.muA) (regs DagReg.muB)
          (regs DagReg.muC) (regs DagReg.muD)
          (regs DagReg.gammaSh) := by
  intro w120 wCur wShift hmCur hmShift
  unfold checkShiftClaimIdx at hchk
  cases hpeel : peelPowerSum idx DagReg.gammaSh 20 DagReg.outShiftClaim with
  | none => simp [hpeel] at hchk
  | some terms =>
    simp only [hpeel] at hchk
    obtain ⟨hlen, hfold⟩ := peelPowerSum_sound hpeel hs
    have hlin := checkLinTermsSPolyEq_sound hchk hs (shiftClaimEnv_atoms regs)
    -- Extract coordinate equations for `wCur` and `wShift` from `w120`
    have hwCur : ∀ (b : Fin 4) (c : Fin 20),
        wCur b c = regs (DagReg.flat120 + (20 * b.val + c.val)) := by
      unfold macroRowOfArray at hmCur
      have hsz80 : (w120.extract 0 80).size = 80 := by
        simp [w120, Array.size_extract, Array.size_ofFn]
      simp only [hsz80, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hmCur
      intro b c
      rw [← hmCur]
      simpa using w120_extract_getElem! regs 0 80 (20 * b.val + c.val) (by omega) (by omega)
    have hsz40 : (w120.extract 80 120).size = 40 := by
      simp [w120, Array.size_extract, Array.size_ofFn]
    unfold shiftInOfArray at hmShift
    simp only [hsz40, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hmShift
    have hwA : ∀ j : Fin 8, wShift.aIn j = regs (DagReg.flat120 + (80 + j.val)) := by
      intro j; rw [← hmShift]
      exact w120_extract_getElem! regs 80 120 j.val (by omega) (by omega)
    have hwC : ∀ j : Fin 8, wShift.cIn j = regs (DagReg.flat120 + (88 + j.val)) := by
      intro j; rw [← hmShift]
      have h := w120_extract_getElem! regs 80 120 (8 + j.val) (by omega) (by omega)
      rwa [show 80 + (8 + j.val) = 88 + j.val by omega] at h
    have hwB : ∀ j : Fin 8, wShift.bIn j = regs (DagReg.flat120 + (96 + j.val)) := by
      intro j; rw [← hmShift]
      have h := w120_extract_getElem! regs 80 120 (16 + j.val) (by omega) (by omega)
      rwa [show 80 + (16 + j.val) = 96 + j.val by omega] at h
    have hwD : ∀ j : Fin 8, wShift.dIn j = regs (DagReg.flat120 + (104 + j.val)) := by
      intro j; rw [← hmShift]
      have h := w120_extract_getElem! regs 80 120 (24 + j.val) (by omega) (by omega)
      rwa [show 80 + (24 + j.val) = 104 + j.val by omega] at h
    have hwSG : ∀ r : Fin 4, wShift.sGPrev r = regs (DagReg.flat120 + (112 + r.val)) := by
      intro r; rw [← hmShift]
      have h := w120_extract_getElem! regs 80 120 (32 + r.val) (by omega) (by omega)
      rwa [show 80 + (32 + r.val) = 112 + r.val by omega] at h
    have hwSBI : ∀ r : Fin 4, wShift.sBInitPrev r = regs (DagReg.flat120 + (116 + r.val)) := by
      intro r; rw [← hmShift]
      have h := w120_extract_getElem! regs 80 120 (36 + r.val) (by omega) (by omega)
      rwa [show 80 + (36 + r.val) = 116 + r.val by omega] at h
    -- Every peeled column term matches `shiftClaimColSPoly c`
    let curM : Nat → Fp5Model := fun c =>
      if hc : c < 20 then
        (foldQuad (wCur 0 ⟨c, hc⟩) (wCur 1 ⟨c, hc⟩) (wCur 2 ⟨c, hc⟩) (wCur 3 ⟨c, hc⟩)
          (regs DagReg.z0) (regs DagReg.z1)).toModel
      else 0
    let shiftM : Nat → Fp5Model := fun c =>
      if h8 : c < 8 then
        (regs DagReg.muA).toModel * (wShift.aIn ⟨c, h8⟩).toModel +
        (regs DagReg.muB).toModel * (wShift.bIn ⟨c, h8⟩).toModel
      else if h16 : c < 16 then
        (regs DagReg.muC).toModel * (wShift.cIn ⟨c - 8, by omega⟩).toModel +
        (regs DagReg.muD).toModel * (wShift.dIn ⟨c - 8, by omega⟩).toModel
      else if c == 16 then
        (regs DagReg.muA).toModel * (wShift.sGPrev 0).toModel +
        (regs DagReg.muB).toModel * (wShift.sGPrev 1).toModel +
        (regs DagReg.muC).toModel * (wShift.sGPrev 2).toModel +
        (regs DagReg.muD).toModel * (wShift.sGPrev 3).toModel
      else if c == 17 then
        (regs DagReg.muA).toModel * (wShift.sBInitPrev 0).toModel +
        (regs DagReg.muB).toModel * (wShift.sBInitPrev 1).toModel +
        (regs DagReg.muC).toModel * (wShift.sBInitPrev 2).toModel +
        (regs DagReg.muD).toModel * (wShift.sBInitPrev 3).toModel
      else 0
    have hterms : ∀ i (hi : i < terms.length),
        terms[i].evalModel regs = curM (0 + i) + shiftM (0 + i) := by
      intro i hi
      have hi20 : i < 20 := by omega
      have hzipLen : i < (terms.zip shiftClaimColSPolys).length := by
        simp [shiftClaimColSPolys, hlen, hi20]
      have hmem : (terms[i]'hi, shiftClaimColSPolys[i]'(by simp [shiftClaimColSPolys, hi20])) ∈
          terms.zip shiftClaimColSPolys := by
        have hget : (terms.zip shiftClaimColSPolys)[i]'hzipLen =
            (terms[i]'hi, shiftClaimColSPolys[i]'(by simp [shiftClaimColSPolys, hi20])) :=
          List.getElem_zip
        rw [← hget]
        exact List.getElem_mem hzipLen
      have heval := hlin _ hmem
      have hsp : shiftClaimColSPolys[i]'(by simp [shiftClaimColSPolys, hi20]) =
          shiftClaimColSPoly i := by
        simp [shiftClaimColSPolys]
      rw [hsp] at heval
      rw [heval, shiftClaimColSPoly_eval regs wCur wShift hwCur hwA hwC hwB hwD hwSG hwSBI i hi20]
      simp [curM, shiftM, hi20]
    -- LHS in `Fp5Model`
    let g : Fp5Model := (regs DagReg.gammaSh).toModel
    have hlhs : (regs DagReg.outShiftClaim).toModel =
        sumRange (fun c => g ^ c * curM c) 20 + sumRange (fun c => g ^ c * shiftM c) 20 := by
      rw [hfold]
      have h1 := foldPowerSumGo_eq_sumRange regs g (fun c => curM c + shiftM c) terms 0 0 hterms
      simp only [pow_zero, zero_add, hlen] at h1
      rw [h1, ← sumRange_add]
      apply sumRange_congr
      intro c _
      ring
    -- RHS (`shiftBatchInitialClaim`) in `Fp5Model`
    have hpow := powersExt5_spec (regs DagReg.gammaSh) 20
    have hrhs : (shiftBatchInitialClaim wCur wShift
        (regs DagReg.z0) (regs DagReg.z1)
        (regs DagReg.muA) (regs DagReg.muB)
        (regs DagReg.muC) (regs DagReg.muD)
        (regs DagReg.gammaSh)).toModel =
        sumRange (fun c => g ^ c * curM c) 20 +
        (sumRange (fun j => g ^ j * shiftM j) 8 +
         sumRange (fun j => g ^ (8 + j) * shiftM (8 + j)) 8) +
        g ^ 16 * shiftM 16 + g ^ 17 * shiftM 17 := by
      unfold shiftBatchInitialClaim
      simp only [Id.run, List.forIn_pure_yield_eq_foldl, pure_bind]
      simp only [Pure.pure, ext5_toModel_add, ext5_toModel_mul]
      rw [foldl_add2_toModel, foldl_add_toModel, ext5_toModel_zero, zero_add]
      have hloop1 :
          ((List.finRange 20).map fun cf =>
            ((powersExt5 (regs DagReg.gammaSh) 20)[cf.val]!.mul
              (foldQuad (wCur 0 cf) (wCur 1 cf) (wCur 2 cf) (wCur 3 cf)
                (regs DagReg.z0) (regs DagReg.z1))).toModel).sum =
          sumRange (fun c => g ^ c * curM c) 20 := by
        apply list_finRange_map_sum
        intro cf
        rw [ext5_toModel_mul, hpow.2 cf.val cf.isLt]
        simp [curM, g, cf.isLt]
      have hloop2 :
          ((List.finRange 8).map fun jf =>
            ((powersExt5 (regs DagReg.gammaSh) 20)[jf.val]!.mul
              (((regs DagReg.muA).mul (wShift.aIn jf)).add
                ((regs DagReg.muB).mul (wShift.bIn jf)))).toModel +
            ((powersExt5 (regs DagReg.gammaSh) 20)[8 + jf.val]!.mul
              (((regs DagReg.muC).mul (wShift.cIn jf)).add
                ((regs DagReg.muD).mul (wShift.dIn jf)))).toModel).sum =
          sumRange (fun j => g ^ j * shiftM j) 8 +
          sumRange (fun j => g ^ (8 + j) * shiftM (8 + j)) 8 := by
        rw [← sumRange_add]
        apply list_finRange_map_sum
        intro jf
        have hj8 : jf.val < 8 := jf.isLt
        have hnot8 : ¬ (8 + jf.val < 8) := by omega
        have hj16 : 8 + jf.val < 16 := by omega
        have hsub : 8 + jf.val - 8 = jf.val := by omega
        simp only [ext5_toModel_mul, ext5_toModel_add, hpow.2 jf.val (by omega),
          hpow.2 (8 + jf.val) (by omega), shiftM, hj8, hnot8, hj16, hsub, ↓reduceDIte, g]
      have hs16 : shiftM 16 =
          (regs DagReg.muA).toModel * (wShift.sGPrev 0).toModel +
          (regs DagReg.muB).toModel * (wShift.sGPrev 1).toModel +
          (regs DagReg.muC).toModel * (wShift.sGPrev 2).toModel +
          (regs DagReg.muD).toModel * (wShift.sGPrev 3).toModel := by
        simp [shiftM]
      have hs17 : shiftM 17 =
          (regs DagReg.muA).toModel * (wShift.sBInitPrev 0).toModel +
          (regs DagReg.muB).toModel * (wShift.sBInitPrev 1).toModel +
          (regs DagReg.muC).toModel * (wShift.sBInitPrev 2).toModel +
          (regs DagReg.muD).toModel * (wShift.sBInitPrev 3).toModel := by
        simp [shiftM]
      rw [hloop1, hloop2, hpow.2 16 (by omega), hpow.2 17 (by omega), hs16, hs17]
      change _ = _
      dsimp only [g]
      ring
    -- Split `sumRange (fun c => g ^ c * shiftM c) 20` into `[0..7] + [8..15] + 16 + 17 + 18 + 19`
    have hsplit : sumRange (fun c => g ^ c * shiftM c) 20 =
        (sumRange (fun j => g ^ j * shiftM j) 8 +
         sumRange (fun j => g ^ (8 + j) * shiftM (8 + j)) 8) +
        g ^ 16 * shiftM 16 + g ^ 17 * shiftM 17 := by
      have h18 : shiftM 18 = 0 := by simp [shiftM]
      have h19 : shiftM 19 = 0 := by simp [shiftM]
      change sumRange (fun c => g ^ c * shiftM c) (((8 + 8) + 1 + 1) + 1 + 1) = _
      rw [sumRange, sumRange, sumRange, sumRange, sumRange_split (fun c => g ^ c * shiftM c) 8 8]
      simp only [h18, h19, mul_zero, add_zero]
    apply toModel_injective
    rw [hlhs, hrhs, hsplit]
    ring

/-- Soundness of `checkShiftClaim`: any `DagSatisfied dag regs` satisfying
`checkShiftClaim dag = true` computes exact `Hop4Air.shiftBatchInitialClaim` at
`DagReg.outShiftClaim`. -/
theorem checkShiftClaim_sound {dag : Array DagEntry} {regs : Nat → GoldilocksExt5}
    (hchk : checkShiftClaim dag = true)
    (hs : WhirVerSchedule.DagSatisfied dag regs) :
    let w120 := Array.ofFn (n := 120) fun i => regs (DagReg.flat120 + i.val)
    ∀ (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5),
      macroRowOfArray (w120.extract 0 80) = some wCur →
      shiftInOfArray (w120.extract 80 120) = some wShift →
      regs DagReg.outShiftClaim =
        shiftBatchInitialClaim wCur wShift
          (regs DagReg.z0) (regs DagReg.z1)
          (regs DagReg.muA) (regs DagReg.muB)
          (regs DagReg.muC) (regs DagReg.muD)
          (regs DagReg.gammaSh) :=
  checkShiftClaimIdx_sound hchk hs

/-! ## 5. Axiom Checks -/

section AxiomChecks

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkShiftClaimIdx_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkShiftClaimIdx_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkShiftClaim_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkShiftClaim_sound

end AxiomChecks

end Cryptix.CertiWHIR.Exec.DagCheck
