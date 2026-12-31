/-
  Proofs/CryptixProofs/CertiWHIR/Exec/TraceExtract/WhirVerExtract.lean
  ---------------------------------------------------------------------
  CertiWHIR Boundary 1 — Complete `WhirVerAir` (`Hop 4` / `Hop 4a` / `Hop 4b`) Extraction:
  1. Unified `TAG_MEM` offline RAM soundness across ALL 4 FSM chips (`s_FsmMathA`, `s_FsmMathB`,
     `s_FsmMerkle`, `s_FsmCh`) → `whirVerAirBusCtx_extract_trace : ChronWhirVerAirTrace`!
  2. End-to-End Transparent `Hop 4`/`4a` Extraction:
     `extract_whirVerAirTrace_of_verifyBoundHop4Transparent` &
     `verifyBoundHop4Transparent_implies_runWhirVerFsm` (direct & bridged `hop4aVk?`).
  3. End-to-End Hiding ZK `Hop 4`/`4b` Extraction:
     `extract_whirVerAirTrace_of_verifyBoundHop4Zk` &
     `verifyBoundHop4Zk_implies_runWhirVerFsm` (direct & bridged `hop4aVk?`).
-/

import CryptixProofs.CertiWHIR.Exec.TraceExtract.WhirVerCore
import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushSound

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.Merkle.Blake2b8Way
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Hop3AirSound
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
open scoped BigOperators

/-! ## 1. Unified 4-Chip `TAG_MEM` Offline RAM Extraction & `whirVerAirBusCtx_extract_trace` -/

/-- Memory enable multiplicity emitted on `TAG_MEM` by any `WhirVerAir` FSM row `w`. -/
def wvMemEn (w : MacroRow Goldilocks) : Goldilocks :=
  match whirVerRowModeOf w with
  | .sFsmMathA => (1 : Goldilocks) - w 1 2
  | .sFsmMathB => w 2 14 + w 2 15 + w 2 16 + w 2 17
  | .sFsmMerkle => w 2 14 + w 2 15 + w 2 17 + w 2 18
  | .sFsmCh => fsmChOh w ⟨2, by decide⟩ + fsmChOh w ⟨10, by decide⟩
  | _ => 0

/-- Whether an FSM row `w` modifies RAM (`true` iff one of the 5 memory-writing opcodes fires). -/
private noncomputable def wvIsWr (w : MacroRow Goldilocks) : Bool :=
  match whirVerRowModeOf w with
  | .sFsmMathA => @decide (w 2 16 + w 2 19 = 1) (Classical.propDecidable _)
  | .sFsmMathB => false
  | .sFsmMerkle => @decide (w 2 14 + w 2 15 = 1) (Classical.propDecidable _)
  | .sFsmCh => @decide (fsmChOh w ⟨2, by decide⟩ + fsmChOh w ⟨10, by decide⟩ = 1) (Classical.propDecidable _)
  | _ => false

/-- Base-field RAM address emitted on `TAG_MEM` by any `WhirVerAir` FSM row `w`. -/
def wvMemAddrGl (w : MacroRow Goldilocks) : Goldilocks :=
  match whirVerRowModeOf w with
  | .sFsmMathA => w 1 18 + w 1 19 * w 1 5
  | .sFsmMathB => w 1 18 + (w 2 14 + w 2 15 + w 2 17) * w 1 4 + w 2 16 * w 1 5
  | .sFsmMerkle => w 1 18 + w 1 19 * w 1 5
  | .sFsmCh => w 1 18 + w 0 5 + Goldilocks.ofNat 256 * w 0 6
  | _ => 0

/-- Old `Ext5` value read on `TAG_MEM` by any `WhirVerAir` FSM row `w`. -/
def wvMemOldV (w : MacroRow Goldilocks) : GoldilocksExt5 :=
  match whirVerRowModeOf w with
  | .sFsmMathA => ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩
  | .sFsmMathB =>
    let isH := w 2 14 + w 2 15
    ⟨isH * w 0 10 + w 2 16 * (w 0 0 + w 2 0) + w 2 17 * w 0 0,
     isH * w 0 11 + w 2 16 * (w 0 1 + w 2 1) + w 2 17 * w 0 1,
     isH * w 0 12 + w 2 16 * (w 0 2 + w 2 2) + w 2 17 * w 0 2,
     isH * w 0 13 + w 2 16 * (w 0 3 + w 2 3) + w 2 17 * w 0 3,
     isH * w 0 14 + w 2 16 * (w 0 4 + w 2 4) + w 2 17 * w 0 4⟩
  | .sFsmMerkle =>
    let isR0 := w 2 14 + w 2 15
    ⟨isR0 * w 0 10 + (w 2 17 + w 2 18) * w 0 5,
     isR0 * w 0 11 + (w 2 17 + w 2 18) * w 0 6,
     isR0 * w 0 12 + (w 2 17 + w 2 18) * w 0 7,
     isR0 * w 0 13 + (w 2 17 + w 2 18) * w 0 8,
     isR0 * w 0 14 + (w 2 17 + w 2 18) * w 0 9⟩
  | .sFsmCh => ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
  | _ => GoldilocksExt5.zero

/-- New `Ext5` value written back on `TAG_MEM` by any `WhirVerAir` FSM row `w`. -/
def wvMemNewV (w : MacroRow Goldilocks) : GoldilocksExt5 :=
  match whirVerRowModeOf w with
  | .sFsmMathA =>
    let maWr := w 2 16 + w 2 19
    ⟨maWr * w 0 15 + (1 - maWr) * w 0 5,
     maWr * w 0 16 + (1 - maWr) * w 0 6,
     maWr * w 0 17 + (1 - maWr) * w 0 7,
     maWr * w 0 18 + (1 - maWr) * w 0 8,
     maWr * w 0 19 + (1 - maWr) * w 0 9⟩
  | .sFsmMathB => wvMemOldV w
  | .sFsmMerkle =>
    let isR0 := w 2 14 + w 2 15
    ⟨isR0 * w 0 15 + (w 2 17 + w 2 18) * w 0 5,
     isR0 * w 0 16 + (w 2 17 + w 2 18) * w 0 6,
     isR0 * w 0 17 + (w 2 17 + w 2 18) * w 0 7,
     isR0 * w 0 18 + (w 2 17 + w 2 18) * w 0 8,
     isR0 * w 0 19 + (w 2 17 + w 2 18) * w 0 9⟩
  | .sFsmCh =>
    let oh2 := fsmChOh w ⟨2, by decide⟩
    let oh10 := fsmChOh w ⟨10, by decide⟩
    ⟨oh2 * (w 1 5 + w 3 0), oh10 * w 0 1, oh10 * w 0 2, oh10 * w 0 3, oh10 * w 0 4⟩
  | _ => GoldilocksExt5.zero

private theorem wvMemEn_mathA {w} (h : whirVerRowModeOf w = .sFsmMathA) : wvMemEn w = (1 : Goldilocks) - w 1 2 := by unfold wvMemEn; rw [h]
private theorem wvMemEn_mathB {w} (h : whirVerRowModeOf w = .sFsmMathB) : wvMemEn w = w 2 14 + w 2 15 + w 2 16 + w 2 17 := by unfold wvMemEn; rw [h]
private theorem wvMemEn_merkle {w} (h : whirVerRowModeOf w = .sFsmMerkle) : wvMemEn w = w 2 14 + w 2 15 + w 2 17 + w 2 18 := by unfold wvMemEn; rw [h]
private theorem wvMemEn_ch {w} (h : whirVerRowModeOf w = .sFsmCh) : wvMemEn w = fsmChOh w ⟨2, by decide⟩ + fsmChOh w ⟨10, by decide⟩ := by unfold wvMemEn; rw [h]

private theorem wvIsWr_mathA {w} (h : whirVerRowModeOf w = .sFsmMathA) :
    wvIsWr w = @decide (w 2 16 + w 2 19 = 1) (Classical.propDecidable _) := by unfold wvIsWr; rw [h]
private theorem wvIsWr_mathB {w} (h : whirVerRowModeOf w = .sFsmMathB) :
    wvIsWr w = false := by unfold wvIsWr; rw [h]
private theorem wvIsWr_merkle {w} (h : whirVerRowModeOf w = .sFsmMerkle) :
    wvIsWr w = @decide (w 2 14 + w 2 15 = 1) (Classical.propDecidable _) := by unfold wvIsWr; rw [h]
private theorem wvIsWr_ch {w} (h : whirVerRowModeOf w = .sFsmCh) :
    wvIsWr w = @decide (fsmChOh w ⟨2, by decide⟩ + fsmChOh w ⟨10, by decide⟩ = 1) (Classical.propDecidable _) := by
  unfold wvIsWr; rw [h]

private theorem wvMemAddrGl_mathA {w} (h : whirVerRowModeOf w = .sFsmMathA) : wvMemAddrGl w = w 1 18 + w 1 19 * w 1 5 := by unfold wvMemAddrGl; rw [h]
private theorem wvMemAddrGl_merkle {w} (h : whirVerRowModeOf w = .sFsmMerkle) : wvMemAddrGl w = w 1 18 + w 1 19 * w 1 5 := by unfold wvMemAddrGl; rw [h]
private theorem wvMemAddrGl_ch {w} (h : whirVerRowModeOf w = .sFsmCh) : wvMemAddrGl w = w 1 18 + w 0 5 + Goldilocks.ofNat 256 * w 0 6 := by unfold wvMemAddrGl; rw [h]

private theorem wvMemOldV_mathA {w} (h : whirVerRowModeOf w = .sFsmMathA) : wvMemOldV w = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ := by unfold wvMemOldV; rw [h]
private theorem wvMemOldV_merkle {w} (h : whirVerRowModeOf w = .sFsmMerkle) :
    wvMemOldV w = ⟨(w 2 14 + w 2 15) * w 0 10 + (w 2 17 + w 2 18) * w 0 5,
      (w 2 14 + w 2 15) * w 0 11 + (w 2 17 + w 2 18) * w 0 6,
      (w 2 14 + w 2 15) * w 0 12 + (w 2 17 + w 2 18) * w 0 7,
      (w 2 14 + w 2 15) * w 0 13 + (w 2 17 + w 2 18) * w 0 8,
      (w 2 14 + w 2 15) * w 0 14 + (w 2 17 + w 2 18) * w 0 9⟩ := by unfold wvMemOldV; rw [h]

private theorem wvMemNewV_mathA {w} (h : whirVerRowModeOf w = .sFsmMathA) :
    wvMemNewV w = ⟨(w 2 16 + w 2 19) * w 0 15 + (1 - (w 2 16 + w 2 19)) * w 0 5,
      (w 2 16 + w 2 19) * w 0 16 + (1 - (w 2 16 + w 2 19)) * w 0 6,
      (w 2 16 + w 2 19) * w 0 17 + (1 - (w 2 16 + w 2 19)) * w 0 7,
      (w 2 16 + w 2 19) * w 0 18 + (1 - (w 2 16 + w 2 19)) * w 0 8,
      (w 2 16 + w 2 19) * w 0 19 + (1 - (w 2 16 + w 2 19)) * w 0 9⟩ := by unfold wvMemNewV; rw [h]
private theorem wvMemNewV_mathB {w} (h : whirVerRowModeOf w = .sFsmMathB) : wvMemNewV w = wvMemOldV w := by unfold wvMemNewV; rw [h]
private theorem wvMemNewV_merkle {w} (h : whirVerRowModeOf w = .sFsmMerkle) :
    wvMemNewV w = ⟨(w 2 14 + w 2 15) * w 0 15 + (w 2 17 + w 2 18) * w 0 5,
      (w 2 14 + w 2 15) * w 0 16 + (w 2 17 + w 2 18) * w 0 6,
      (w 2 14 + w 2 15) * w 0 17 + (w 2 17 + w 2 18) * w 0 7,
      (w 2 14 + w 2 15) * w 0 18 + (w 2 17 + w 2 18) * w 0 8,
      (w 2 14 + w 2 15) * w 0 19 + (w 2 17 + w 2 18) * w 0 9⟩ := by unfold wvMemNewV; rw [h]
private theorem wvMemNewV_ch {w} (h : whirVerRowModeOf w = .sFsmCh) :
    wvMemNewV w = ⟨fsmChOh w ⟨2, by decide⟩ * (w 1 5 + w 3 0),
      fsmChOh w ⟨10, by decide⟩ * w 0 1, fsmChOh w ⟨10, by decide⟩ * w 0 2,
      fsmChOh w ⟨10, by decide⟩ * w 0 3, fsmChOh w ⟨10, by decide⟩ * w 0 4⟩ := by unfold wvMemNewV; rw [h]

private theorem wv_glNetFlowInt_append (l1 l2 : List GlBusItem) (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt (l1 ++ l2) tag vals = glNetFlowInt l1 tag vals + glNetFlowInt l2 tag vals := by
  unfold glNetFlowInt; rw [List.filter_append, List.map_append, List.sum_append]

private theorem wv_glNetFlowInt_flatMap {α : Type*} (l : List α) (f : α → List GlBusItem)
    (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt (l.flatMap f) tag vals = (l.map fun x => glNetFlowInt (f x) tag vals).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih => rw [List.flatMap_cons, wv_glNetFlowInt_append, List.map_cons, List.sum_cons, ih]

private theorem wv_glNetFlowInt_eq_zero_of_all_ne_tag {l : List GlBusItem} {tag : ℕ}
    {vals : List Goldilocks} (hne : ∀ it ∈ l, it.2.1 ≠ tag) :
    glNetFlowInt l tag vals = 0 := by
  unfold glNetFlowInt
  have hf : l.filter (fun it => decide (it.2.1 = tag ∧ it.2.2 = vals)) = [] := by
    rw [List.filter_eq_nil_iff]; intro it hit; simp [hne it hit]
  rw [hf]; rfl

private theorem wv_glSignInt_one : glSignInt (1 : Goldilocks) = 1 := rfl
private theorem wv_glSignInt_neg_one : glSignInt (-1 : Goldilocks) = -1 := by decide
private theorem wv_glSignInt_zero : glSignInt (0 : Goldilocks) = 0 := by decide

private theorem wv_gl_toZMod_eq_natCast_toNat (x : Goldilocks) :
    x.toZMod = (x.toNat : GoldilocksField) := by
  rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]

private theorem wv_gl_zero_add_zero : (0 : Goldilocks) + 0 = 0 :=
  toZMod_injective (by rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add])
private theorem wv_gl_one_add_zero : (1 : Goldilocks) + 0 = 1 :=
  toZMod_injective (by rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, add_zero])
private theorem wv_gl_zero_add_one : (0 : Goldilocks) + 1 = 1 :=
  toZMod_injective (by rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, Goldilocks.toZMod_one, zero_add])
private theorem wv_gl_one_mul_one : (1 : Goldilocks) * 1 = 1 :=
  toZMod_injective (by rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, one_mul])
private theorem wv_gl_one_sub_zero : (1 : Goldilocks) - 0 = 1 :=
  toZMod_injective (by rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_zero])
private theorem wv_gl_zero_ne_one : (0 : Goldilocks) ≠ 1 := by decide

private theorem wv_gl_oh7_pair_bool {f : Fin 7 → Goldilocks} {k0 : Fin 7}
    (h1 : f k0 = 1) (h0 : ∀ j : Fin 7, j ≠ k0 → f j = 0) (a b : Fin 7) (hab : a ≠ b) :
    f a + f b = 0 ∨ f a + f b = 1 := by
  by_cases ha : a = k0
  · subst ha; rw [h1, h0 b hab.symm, wv_gl_one_add_zero]; exact Or.inr rfl
  · by_cases hb : b = k0
    · subst hb; rw [h0 a ha, h1, wv_gl_zero_add_one]; exact Or.inr rfl
    · rw [h0 a ha, h0 b hb, wv_gl_zero_add_zero]; exact Or.inl rfl

private theorem wv_gl_oh7_pair_disj {f : Fin 7 → Goldilocks} {k0 : Fin 7}
    (h0 : ∀ j : Fin 7, j ≠ k0 → f j = 0) {a b c : Fin 7} (hca : c ≠ a) (hcb : c ≠ b)
    (hsum : f a + f b = 1) : f c = 0 := by
  by_cases hc : c = k0
  · exfalso; subst hc; rw [h0 a hca.symm, h0 b hcb.symm, wv_gl_zero_add_zero] at hsum
    exact wv_gl_zero_ne_one hsum
  · exact h0 c hc

private theorem wv_pos_add_neg_ite (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℤ) else 0) + (if Q then (-1 : ℤ) else 0) =
    (if P then (1 : ℤ) else 0) - (if Q then (1 : ℤ) else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem wv_neg_add_ite (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (-1 : ℤ) else 0) + (if Q then (1 : ℤ) else 0) =
    (if Q then (1 : ℤ) else 0) - (if P then (1 : ℤ) else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem wv_list_sum_ite_one {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map fun x => if P x then (1 : ℤ) else 0).sum = ((l.filter fun x => decide (P x)).length : ℤ) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    by_cases h : P a
    · simp [h]; omega
    · simp [h]

private theorem wv_list_mem_at {α : Type*} {xs : List α} {x : α} (i : ℕ) (hi : i < xs.length)
    (hx : x = xs[i]'hi) : x ∈ xs := hx ▸ List.getElem_mem hi

/-- Per-row `wvMemEn` booleanity, write-implies-access, read-preserves-value, `prevTs ≤ step`,
and exact `whirVerMemStep` alignment across ALL 4 FSM chips! -/
private theorem wv_row_mem_props {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}
    (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    {u v : FsmExecVertex} {w : MacroRow Goldilocks}
    (he : whirVerFsmEdge W g = some (u, v, w)) :
    (wvMemEn w = 0 ∨ wvMemEn w = 1) ∧
    (wvIsWr w = true → wvMemEn w = 1) ∧
    (wvMemEn w = 1 → wvIsWr w = false → wvMemNewV w = wvMemOldV w) ∧
    (wvMemEn w = 1 → (w 2 10).toNat ≤ 2 ^ 24 → (w 2 10).toNat ≤ (w 1 0).toNat) ∧
    (∀ (acc : ℕ → GoldilocksExt5) (a : ℕ),
      whirVerMemStep u w acc a = if wvIsWr w && (wvMemAddrGl w).toNat == a then wvMemNewV w else acc a) := by
  have hpre := whirVer_fsmRow_pre_header C he
  have hwEq : w = W g := hpre.1
  have hSel0 := whirVer_fsmSel_zero_of_ne C (g := g)
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (by decide)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  have hPrevOf : (W g 1 0 - W g 2 10 = W g 2 11 + fieldOfNat 256 * W g 2 12 + fieldOfNat 65536 * W g 2 13) →
      (W g 2 11).toNat < 256 → (W g 2 12).toNat < 256 → (W g 2 13).toNat < 256 →
      (W g 2 10).toNat ≤ 2 ^ 24 → (W g 2 10).toNat ≤ (W g 1 0).toNat := by
    intro hdt hb0 hb1 hb2 hptLe
    let dtN := (W g 2 11).toNat + 256 * (W g 2 12).toNat + 65536 * (W g 2 13).toNat
    have hdtLt : dtN < 2 ^ 24 := by omega
    have hAdd : W g 2 10 + Goldilocks.ofNat dtN = W g 1 0 := toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hdt
      rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_add,
          Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_fieldOfNat,
          wv_gl_toZMod_eq_natCast_toNat (W g 2 11), wv_gl_toZMod_eq_natCast_toNat (W g 2 12),
          wv_gl_toZMod_eq_natCast_toNat (W g 2 13)] at hz
      rw [Goldilocks.toZMod_add, toZMod_ofNat]
      have hcast : (dtN : GoldilocksField) =
          (W g 2 11).toNat + 256 * (W g 2 12).toNat + 65536 * (W g 2 13).toNat := by
        dsimp only [dtN]; push_cast; rfl
      simp only [Nat.cast_ofNat] at hz
      rw [hcast, ← hz]; ring)
    have hZ : ((W g 2 10).toNat + dtN : ℕ) % Goldilocks.order = (W g 1 0).toNat := by
      have h1 := congrArg Goldilocks.toNat hAdd
      have hsum : W g 2 10 + Goldilocks.ofNat dtN = Goldilocks.ofNat ((W g 2 10).toNat + dtN) := toZMod_injective (by
        rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, wv_gl_toZMod_eq_natCast_toNat]; push_cast; rfl)
      have hmod : (Goldilocks.ofNat ((W g 2 10).toNat + dtN)).toNat = ((W g 2 10).toNat + dtN) % Goldilocks.order := by
        rw [gl_toNat_eq_toZMod_val, toZMod_ofNat, ZMod.val_natCast]
      rw [hsum, hmod] at h1; exact h1
    have hwrap : (W g 2 10).toNat + dtN < Goldilocks.order := by unfold Goldilocks.order; omega
    rw [Nat.mod_eq_of_lt hwrap] at hZ; omega
  subst hwEq
  unfold whirVerFsmEdge at he; dsimp only at he
  cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at he
  all_goals try (cases he; done)
  · -- `.sFsmMathA`
    have hma := (C.mode_iff g).2.2.2.2.2.2.2.2.2.1.mpr hmd
    have hbo : ∀ k : Fin 7,
        (match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17
                          | 4 => W g 2 18 | 5 => W g 2 19 | _ => W g 1 2) = 0 ∨
        (match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17
                          | 4 => W g 2 18 | 5 => W g 2 19 | _ => W g 1 2) = 1 := fun k => by
      have hr : selFsmMathA (W g) * _ * (_ - 1) = Goldilocks.zero :=
        C.hFsmMathARes g _ (by
          unfold fsmMathAResiduals
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))))
      exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hma (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hr
        rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul] at hz ⊢
        rw [← mul_assoc]; exact hz)))
    have hs0 : W g 2 14 + W g 2 15 + W g 2 16 + W g 2 17 + W g 2 18 + W g 2 19 + W g 1 2 = 1 :=
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hma (C.hFsmMathARes g _ (by
        unfold fsmMathAResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ List.mem_cons_self))))))
    let fMa : Fin 7 → Goldilocks := fun k =>
      match k.val with
      | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16
      | 3 => W g 2 17 | 4 => W g 2 18 | 5 => W g 2 19 | _ => W g 1 2
    obtain ⟨k0, hk1, hk0⟩ := gl_oneHot_unique (by decide) fMa hbo (by rw [wv_gl_sum_fin7_eq]; exact hs0)
    have hwrBool : W g 2 16 + W g 2 19 = 0 ∨ W g 2 16 + W g 2 19 = 1 :=
      wv_gl_oh7_pair_bool hk1 hk0 2 5 (by decide)
    have hwrImpEn : W g 2 16 + W g 2 19 = 1 → (1 : Goldilocks) - W g 1 2 = 1 := fun h => by
      have h60 : W g 1 2 = 0 := wv_gl_oh7_pair_disj hk0 (a := 2) (b := 5) (c := 6) (by decide) (by decide) h
      rw [h60, wv_gl_one_sub_zero]
    refine ⟨by rw [wvMemEn_mathA hmd]; exact C.fsmMathA_memEn_bool hmd,
      fun hw => by rw [wvMemEn_mathA hmd]; rw [wvIsWr_mathA hmd] at hw; exact hwrImpEn (@of_decide_eq_true _ (Classical.propDecidable _) hw),
      fun _ hnw => by
        rw [wvIsWr_mathA hmd] at hnw
        have hwr0 : W g 2 16 + W g 2 19 = 0 := hwrBool.resolve_right (@of_decide_eq_false _ (Classical.propDecidable _) hnw)
        rw [wvMemNewV_mathA hmd, wvMemOldV_mathA hmd, hwr0]
        rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring),
      fun hen hptLe => by
        rw [wvMemEn_mathA hmd] at hen
        have h11 : selFsmMathA (W g) * ((1 : Goldilocks) - W g 1 2) = 1 := by rw [hma, hen]; exact wv_gl_one_mul_one
        have hdt : W g 1 0 - W g 2 10 = W g 2 11 + fieldOfNat 256 * W g 2 12 + fieldOfNat 65536 * W g 2 13 :=
          gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h11 (C.hFsmMathARes g _ (by
            unfold fsmMathAResiduals
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (wv_list_mem_at 7 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))))))
        have hMem : ∀ it ∈ fsmMathABusItems (W g), it ∈ whirVerTraceBusItems phaseTable W := fun it hi =>
          List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by unfold whirVerRowBusItems; dsimp only; rw [hmd]; exact hi⟩
        have hb0 : (W g 2 11).toNat < 256 := (C.hXorSound (by
          have hEq : ((1 : Goldilocks), tagXor, [W g 2 11, 0, W g 2 11]) =
              ((1 : Goldilocks) - W g 1 2, tagXor, [W g 2 11, 0, W g 2 11]) := by rw [hen]
          rw [hEq]; exact hMem _ (by unfold fsmMathABusItems; exact List.mem_append_right _ (wv_list_mem_at 2 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))).1
        have hb1 : (W g 2 12).toNat < 256 := (C.hXorSound (by
          have hEq : ((1 : Goldilocks), tagXor, [W g 2 12, 0, W g 2 12]) =
              ((1 : Goldilocks) - W g 1 2, tagXor, [W g 2 12, 0, W g 2 12]) := by rw [hen]
          rw [hEq]; exact hMem _ (by unfold fsmMathABusItems; exact List.mem_append_right _ (wv_list_mem_at 3 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))).1
        have hb2 : (W g 2 13).toNat < 256 := (C.hXorSound (by
          have hEq : ((1 : Goldilocks), tagXor, [W g 2 13, 0, W g 2 13]) =
              ((1 : Goldilocks) - W g 1 2, tagXor, [W g 2 13, 0, W g 2 13]) := by rw [hen]
          rw [hEq]; exact hMem _ (by unfold fsmMathABusItems; exact List.mem_append_right _ (wv_list_mem_at 4 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))).1
        exact hPrevOf hdt hb0 hb1 hb2 hptLe,
      fun acc a => by
        unfold whirVerMemStep
        rw [wvIsWr_mathA hmd, wvMemAddrGl_mathA hmd, wvMemNewV_mathA hmd, hma,
          hSel0.2.1 (by rw [hmd]; decide), hSel0.2.2.2 (by rw [hmd]; decide)]
        rcases hwrBool with hwr0 | hwr1
        · rw [hwr0, @decide_eq_false _ (Classical.propDecidable _) wv_gl_zero_ne_one]
          simp only [h0ne1, h1eq1, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · rw [hwr1, @decide_eq_true _ (Classical.propDecidable _) rfl]
          simp only [h0ne1, h1eq1, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          by_cases ha : (W g 1 18 + W g 1 19 * W g 1 5).toNat == a
          · simp only [ha, ↓reduceIte]; rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
            all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_one]; ring)
          · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte]⟩
  · -- `.sFsmMerkle`
    have hmk := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.1.mpr hmd
    have hbo : ∀ k : Fin 7,
        (match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17
                          | 4 => W g 2 18 | 5 => W g 1 2 | _ => W g 1 9) = 0 ∨
        (match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17
                          | 4 => W g 2 18 | 5 => W g 1 2 | _ => W g 1 9) = 1 := fun k => by
      have hr : selFsmMerkle (W g) * _ * (_ - 1) = Goldilocks.zero :=
        C.hFsmMerkleRes g _ (by
          unfold fsmMerkleResiduals
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))
      exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hmk (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hr
        rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul] at hz ⊢
        rw [← mul_assoc]; exact hz)))
    have hs0 : W g 2 14 + W g 2 15 + W g 2 16 + W g 2 17 + W g 2 18 + W g 1 2 + W g 1 9 = 1 :=
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hmk (C.hFsmMerkleRes g _ (by
        unfold fsmMerkleResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))))
    let fMk : Fin 7 → Goldilocks := fun k =>
      match k.val with
      | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16
      | 3 => W g 2 17 | 4 => W g 2 18 | 5 => W g 1 2 | _ => W g 1 9
    obtain ⟨k0, hk1, hk0⟩ := gl_oneHot_unique (by decide) fMk hbo (by rw [wv_gl_sum_fin7_eq]; exact hs0)
    have hr0Bool : W g 2 14 + W g 2 15 = 0 ∨ W g 2 14 + W g 2 15 = 1 :=
      wv_gl_oh7_pair_bool hk1 hk0 0 1 (by decide)
    have hr1Disj : W g 2 14 + W g 2 15 = 1 → W g 2 17 = 0 ∧ W g 2 18 = 0 := fun hr1 =>
      ⟨wv_gl_oh7_pair_disj hk0 (a := 0) (b := 1) (c := 3) (by decide) (by decide) hr1,
       wv_gl_oh7_pair_disj hk0 (a := 0) (b := 1) (c := 4) (by decide) (by decide) hr1⟩
    refine ⟨by rw [wvMemEn_merkle hmd]; exact (C.fsmMerkle_memEn_bool hmd).1,
      fun hw => by
        rw [wvMemEn_merkle hmd]; rw [wvIsWr_merkle hmd] at hw
        have hr1 := @of_decide_eq_true _ (Classical.propDecidable _) hw
        obtain ⟨h30, h40⟩ := hr1Disj hr1
        rw [hr1, h30, h40, wv_gl_one_add_zero, wv_gl_one_add_zero],
      fun _ hnw => by
        rw [wvIsWr_merkle hmd] at hnw
        have hr0 : W g 2 14 + W g 2 15 = 0 := hr0Bool.resolve_right (@of_decide_eq_false _ (Classical.propDecidable _) hnw)
        rw [wvMemNewV_merkle hmd, wvMemOldV_merkle hmd, hr0]
        rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero]; ring),
      fun hen hptLe => by
        rw [wvMemEn_merkle hmd] at hen
        have h11 : selFsmMerkle (W g) * (W g 2 14 + W g 2 15 + W g 2 17 + W g 2 18) = 1 := by rw [hmk, hen]; exact wv_gl_one_mul_one
        have hdt : W g 1 0 - W g 2 10 = W g 2 11 + fieldOfNat 256 * W g 2 12 + fieldOfNat 65536 * W g 2 13 :=
          gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h11 (C.hFsmMerkleRes g _ (by
            unfold fsmMerkleResiduals
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              (wv_list_mem_at 2 (by simp only [List.length_cons, List.length_nil]; decide) rfl))))))
        have hMem : ∀ it ∈ fsmMerkleBusItems (W g), it ∈ whirVerTraceBusItems phaseTable W := fun it hi =>
          List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by unfold whirVerRowBusItems; dsimp only; rw [hmd]; exact hi⟩
        have hb0 : (W g 2 11).toNat < 256 := (C.hXorSound (by
          have hEq : ((1 : Goldilocks), tagXor, [W g 2 11, 0, W g 2 11]) =
              (W g 2 14 + W g 2 15 + W g 2 17 + W g 2 18, tagXor, [W g 2 11, 0, W g 2 11]) := by rw [hen]
          rw [hEq]; exact hMem _ (by unfold fsmMerkleBusItems; exact List.mem_append_right _ (wv_list_mem_at 2 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))).1
        have hb1 : (W g 2 12).toNat < 256 := (C.hXorSound (by
          have hEq : ((1 : Goldilocks), tagXor, [W g 2 12, 0, W g 2 12]) =
              (W g 2 14 + W g 2 15 + W g 2 17 + W g 2 18, tagXor, [W g 2 12, 0, W g 2 12]) := by rw [hen]
          rw [hEq]; exact hMem _ (by unfold fsmMerkleBusItems; exact List.mem_append_right _ (wv_list_mem_at 3 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))).1
        have hb2 : (W g 2 13).toNat < 256 := (C.hXorSound (by
          have hEq : ((1 : Goldilocks), tagXor, [W g 2 13, 0, W g 2 13]) =
              (W g 2 14 + W g 2 15 + W g 2 17 + W g 2 18, tagXor, [W g 2 13, 0, W g 2 13]) := by rw [hen]
          rw [hEq]; exact hMem _ (by unfold fsmMerkleBusItems; exact List.mem_append_right _ (wv_list_mem_at 4 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))).1
        exact hPrevOf hdt hb0 hb1 hb2 hptLe,
      fun acc a => by
        unfold whirVerMemStep
        rw [wvIsWr_merkle hmd, wvMemAddrGl_merkle hmd, wvMemNewV_merkle hmd, hmk,
          hSel0.1 (by rw [hmd]; decide), hSel0.2.2.2 (by rw [hmd]; decide)]
        rcases hr0Bool with hr0 | hr1
        · rw [hr0, @decide_eq_false _ (Classical.propDecidable _) wv_gl_zero_ne_one]
          simp only [h0ne1, h1eq1, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · obtain ⟨h30, h40⟩ := hr1Disj hr1
          have h34 : W g 2 17 + W g 2 18 = 0 := by rw [h30, h40, wv_gl_zero_add_zero]
          rw [hr1, h34, @decide_eq_true _ (Classical.propDecidable _) rfl]
          simp only [h0ne1, h1eq1, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          by_cases ha : (W g 1 18 + W g 1 19 * W g 1 5).toNat == a
          · simp only [ha, ↓reduceIte]; rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
            all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring)
          · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte]⟩
  · -- `.sFsmMathB` (READ-ONLY!)
    have hmb := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
    refine ⟨by rw [wvMemEn_mathB hmd]; exact C.fsmMathB_memEn_bool hmd,
      fun hw => (by rw [wvIsWr_mathB hmd] at hw; exact Bool.noConfusion hw),
      fun _ _ => wvMemNewV_mathB hmd,
      fun hen hptLe => by
        rw [wvMemEn_mathB hmd] at hen
        have h11 : selFsmMathB (W g) * (W g 2 14 + W g 2 15 + W g 2 16 + W g 2 17) = 1 := by rw [hmb, hen]; exact wv_gl_one_mul_one
        have hdt : W g 1 0 - W g 2 10 = W g 2 11 + fieldOfNat 256 * W g 2 12 + fieldOfNat 65536 * W g 2 13 :=
          gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h11 (C.hFsmMathBRes g _ (by
            unfold fsmMathBResiduals
            exact List.mem_append_left _ (List.mem_append_right _
              (wv_list_mem_at 16 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))))
        have hMem : ∀ it ∈ fsmMathBBusItems (W g), it ∈ whirVerTraceBusItems phaseTable W := fun it hi =>
          List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by unfold whirVerRowBusItems; dsimp only; rw [hmd]; exact hi⟩
        have hb0 : (W g 2 11).toNat < 256 := (C.hXorSound (by
          have hEq : ((1 : Goldilocks), tagXor, [W g 2 11, 0, W g 2 11]) =
              (W g 2 14 + W g 2 15 + W g 2 16 + W g 2 17, tagXor, [W g 2 11, 0, W g 2 11]) := by rw [hen]
          rw [hEq]; exact hMem _ (by unfold fsmMathBBusItems; exact List.mem_append_right _ (wv_list_mem_at 2 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))).1
        have hb1 : (W g 2 12).toNat < 256 := (C.hXorSound (by
          have hEq : ((1 : Goldilocks), tagXor, [W g 2 12, 0, W g 2 12]) =
              (W g 2 14 + W g 2 15 + W g 2 16 + W g 2 17, tagXor, [W g 2 12, 0, W g 2 12]) := by rw [hen]
          rw [hEq]; exact hMem _ (by unfold fsmMathBBusItems; exact List.mem_append_right _ (wv_list_mem_at 3 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))).1
        have hb2 : (W g 2 13).toNat < 256 := (C.hXorSound (by
          have hEq : ((1 : Goldilocks), tagXor, [W g 2 13, 0, W g 2 13]) =
              (W g 2 14 + W g 2 15 + W g 2 16 + W g 2 17, tagXor, [W g 2 13, 0, W g 2 13]) := by rw [hen]
          rw [hEq]; exact hMem _ (by unfold fsmMathBBusItems; exact List.mem_append_right _ (wv_list_mem_at 4 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))).1
        exact hPrevOf hdt hb0 hb1 hb2 hptLe,
      fun acc a => by
        unfold whirVerMemStep
        rw [wvIsWr_mathB hmd, hSel0.1 (by rw [hmd]; decide), hSel0.2.1 (by rw [hmd]; decide), hSel0.2.2.2 (by rw [hmd]; decide)]
        simp only [h0ne1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]⟩
  · -- `.sFsmCh` (`oh 2 = 1` or `oh 10 = 1`, BOTH write!)
    have hch := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
    obtain ⟨_, k0, hk1, hk0⟩ := C.fsmChOh_oneHot hmd
    have hPair := C.fsmChOh_pair_bool hmd (k1 := ⟨2, by decide⟩) (k2 := ⟨10, by decide⟩) (by decide)
    refine ⟨by rw [wvMemEn_ch hmd]; exact hPair,
      fun hw => by rw [wvMemEn_ch hmd]; rw [wvIsWr_ch hmd] at hw; exact @of_decide_eq_true _ (Classical.propDecidable _) hw,
      fun hen hnw => by rw [wvMemEn_ch hmd] at hen; rw [wvIsWr_ch hmd] at hnw; exact absurd hen (@of_decide_eq_false _ (Classical.propDecidable _) hnw),
      fun hen hptLe => by
        rw [wvMemEn_ch hmd] at hen
        have h11 : selFsmCh (W g) * (fsmChOh (W g) ⟨2, by decide⟩ + fsmChOh (W g) ⟨10, by decide⟩) = 1 := by
          rw [hch, hen]; exact wv_gl_one_mul_one
        have hdt : W g 1 0 - W g 2 10 = W g 2 11 + fieldOfNat 256 * W g 2 12 + fieldOfNat 65536 * W g 2 13 :=
          gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h11 (C.hFsmChRes g _ (by
            unfold fsmChResiduals
            exact List.mem_append_right _
              (wv_list_mem_at 19 (by simp only [List.length_cons, List.length_nil]; decide) rfl))))
        have hMem : ∀ it ∈ fsmChBusItems (W g), it ∈ whirVerTraceBusItems phaseTable W := fun it hi =>
          List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by unfold whirVerRowBusItems; dsimp only; rw [hmd]; exact hi⟩
        have hb0 : (W g 2 11).toNat < 256 := (C.hXorSound (by
          have hEq : ((1 : Goldilocks), tagXor, [W g 2 11, 0, W g 2 11]) =
              (fsmChOh (W g) ⟨2, by decide⟩ + fsmChOh (W g) ⟨10, by decide⟩, tagXor, [W g 2 11, 0, W g 2 11]) := by rw [hen]
          rw [hEq]; exact hMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (wv_list_mem_at 2 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))).1
        have hb1 : (W g 2 12).toNat < 256 := (C.hXorSound (by
          have hEq : ((1 : Goldilocks), tagXor, [W g 2 12, 0, W g 2 12]) =
              (fsmChOh (W g) ⟨2, by decide⟩ + fsmChOh (W g) ⟨10, by decide⟩, tagXor, [W g 2 12, 0, W g 2 12]) := by rw [hen]
          rw [hEq]; exact hMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (wv_list_mem_at 3 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))).1
        have hb2 : (W g 2 13).toNat < 256 := (C.hXorSound (by
          have hEq : ((1 : Goldilocks), tagXor, [W g 2 13, 0, W g 2 13]) =
              (fsmChOh (W g) ⟨2, by decide⟩ + fsmChOh (W g) ⟨10, by decide⟩, tagXor, [W g 2 13, 0, W g 2 13]) := by rw [hen]
          rw [hEq]; exact hMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (wv_list_mem_at 4 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))).1
        exact hPrevOf hdt hb0 hb1 hb2 hptLe,
      fun acc a => by
        unfold whirVerMemStep
        rw [wvIsWr_ch hmd, wvMemAddrGl_ch hmd, wvMemNewV_ch hmd, hch,
          hSel0.1 (by rw [hmd]; decide), hSel0.2.1 (by rw [hmd]; decide)]
        by_cases hk2 : k0 = ⟨2, by decide⟩
        · have h2 : fsmChOh (W g) ⟨2, by decide⟩ = 1 := hk2 ▸ hk1
          have h10 : fsmChOh (W g) ⟨10, by decide⟩ = 0 := hk0 ⟨10, by decide⟩ (by rw [hk2]; decide)
          have h11 : selFsmCh (W g) * fsmChOh (W g) ⟨2, by decide⟩ = 1 := by rw [hch, h2]; exact wv_gl_one_mul_one
          have hw5 : W g 0 5 = 0 := gl_mul_eq_zero_of_one h11 (C.hFsmChRes g _ (by
            unfold fsmChResiduals
            exact List.mem_append_right _ (wv_list_mem_at 20 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))
          have hw6 : W g 0 6 = 0 := gl_mul_eq_zero_of_one h11 (C.hFsmChRes g _ (by
            unfold fsmChResiduals
            exact List.mem_append_right _ (wv_list_mem_at 21 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))
          have haddrEq : W g 1 18 + W g 0 5 + Goldilocks.ofNat 256 * W g 0 6 = W g 1 18 := by
            rw [hw5, hw6]; apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero]; ring
          rw [h2, h10, haddrEq, wv_gl_one_add_zero, @decide_eq_true _ (Classical.propDecidable _) rfl]
          simp only [h0ne1, h1eq1,
            Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          by_cases ha : (W g 1 18).toNat == a
          · simp only [ha, ↓reduceIte]; dsimp only [GoldilocksExt5.embed]
            rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · apply toZMod_injective
              change (W g 1 5 + W g 3 0).toZMod = (1 * (W g 1 5 + W g 3 0)).toZMod
              rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, one_mul]
            all_goals (apply toZMod_injective; change (0 : Goldilocks).toZMod = _; rw [Goldilocks.toZMod_zero, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, zero_mul])
          · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte]
        · by_cases hk10 : k0 = ⟨10, by decide⟩
          · have h10 : fsmChOh (W g) ⟨10, by decide⟩ = 1 := hk10 ▸ hk1
            have h2 : fsmChOh (W g) ⟨2, by decide⟩ = 0 := hk0 ⟨2, by decide⟩ (by rw [hk10]; decide)
            have haddrEq : W g 1 18 + W g 0 5 + Goldilocks.ofNat 256 * W g 0 6 =
                W g 1 18 + (W g 0 5 + fieldOfNat 256 * W g 0 6) := toZMod_injective (by
              rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_add,
                  Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_fieldOfNat]; ring)
            rw [h2, h10, haddrEq, wv_gl_zero_add_one, @decide_eq_true _ (Classical.propDecidable _) rfl]
            simp only [h0ne1, h1eq1,
              Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            by_cases ha : (W g 1 18 + (W g 0 5 + fieldOfNat 256 * W g 0 6)).toNat == a
            · simp only [ha, ↓reduceIte]; rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · apply toZMod_injective; change (0 : Goldilocks).toZMod = _; rw [Goldilocks.toZMod_zero, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, zero_mul]
              all_goals (apply toZMod_injective; rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, one_mul])
            · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte]
          · have h2 : fsmChOh (W g) ⟨2, by decide⟩ = 0 := hk0 ⟨2, by decide⟩ (Ne.symm hk2)
            have h10 : fsmChOh (W g) ⟨10, by decide⟩ = 0 := hk0 ⟨10, by decide⟩ (Ne.symm hk10)
            rw [h2, h10, wv_gl_zero_add_zero, @decide_eq_false _ (Classical.propDecidable _) wv_gl_zero_ne_one]
            simp only [h0ne1, h1eq1,
              Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]⟩

/-- **Unified 4-Chip `TAG_MEM` Offline RAM Soundness (`whirVer_offline_ram_sound`):**
Discharges ALL 4 FSM chips' `addr < cfg.memSize` bounds AND exact chronological `mem_consistent`! -/
theorem whirVer_offline_ram_sound {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (hValid : cfg.isValid = true) :
    let fsmRows := (List.finRange (2 ^ (m - 2))).filterMap (whirVerFsmEdge W)
    (∀ g e, whirVerFsmEdge W g = some e → wvMemEn (W g) = 1 → (wvMemAddrGl (W g)).toNat < cfg.memSize) ∧
    (∀ (hist : List (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks))
       (u v : FsmExecVertex) (w : MacroRow Goldilocks),
       (u, v, w) ∈ fsmRows →
       hist.length = u.step →
       (∀ (k : Nat) (hk : k < hist.length), hist[k] ∈ fsmRows ∧ hist[k].1.step = k) →
       let memAt : Nat → GoldilocksExt5 :=
         hist.foldl (fun acc e => whirVerMemStep e.1 e.2.2 acc) (fun _ => GoldilocksExt5.zero)
       (selFsmMathA w = 1 → 1 - w 1 2 = 1 →
         memAt (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩) ∧
       (selFsmMathB w = 1 → w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 →
         let isH := w 2 14 + w 2 15
         memAt (w 1 18 + (isH + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat =
           ⟨isH * w 0 10 + w 2 16 * (w 0 0 + w 2 0) + w 2 17 * w 0 0,
            isH * w 0 11 + w 2 16 * (w 0 1 + w 2 1) + w 2 17 * w 0 1,
            isH * w 0 12 + w 2 16 * (w 0 2 + w 2 2) + w 2 17 * w 0 2,
            isH * w 0 13 + w 2 16 * (w 0 3 + w 2 3) + w 2 17 * w 0 3,
            isH * w 0 14 + w 2 16 * (w 0 4 + w 2 4) + w 2 17 * w 0 4⟩) ∧
       (selFsmMerkle w = 1 → w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 →
         let isR0 := w 2 14 + w 2 15
         memAt (w 1 18 + w 1 19 * w 1 5).toNat =
           ⟨isR0 * w 0 10 + (w 2 17 + w 2 18) * w 0 5,
            isR0 * w 0 11 + (w 2 17 + w 2 18) * w 0 6,
            isR0 * w 0 12 + (w 2 17 + w 2 18) * w 0 7,
            isR0 * w 0 13 + (w 2 17 + w 2 18) * w 0 8,
            isR0 * w 0 14 + (w 2 17 + w 2 18) * w 0 9⟩) ∧
       (selFsmCh w = 1 → fsmChOh w ⟨10, by decide⟩ = 1 →
         memAt (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)) := by
  classical
  intro fsmRows
  let edges := fsmRows.map fun e => (e.1, e.2.1)
  have hFlow := whirVer_fsmExec_flow_sound C
  have hSMem := whirVer_sMem_unique_chain C hValid
  have hcfg := whirVerConfig_isValid_unpack hValid
  have hMemLe : cfg.memSize ≤ 65536 := hcfg.2.2.2.2.1
  have hEdgeValid : ∀ e ∈ edges, e.1 ≠ FsmExecVertex.halt ∧ (e.2 = FsmExecVertex.halt ∨ e.2.step = e.1.step + 1) := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hm, rfl⟩
    rcases List.mem_filterMap.mp hm with ⟨g, _, hge⟩
    have hp := whirVer_fsmRow_pre_header C hge
    exact ⟨hp.2.2.2.1, hp.2.2.2.2.2.1⟩
  have hneIH : FsmExecVertex.init ≠ FsmExecVertex.halt := by
    intro h; have := congrArg FsmExecVertex.st h
    dsimp [FsmExecVertex.init, FsmExecVertex.halt, fsmHaltSentinel, pcHaltSentinel] at this; omega
  obtain ⟨path, h2, hP0, hPLast, hPStep, hPerm⟩ := dag_flow_zero_ghost_exec
    FsmExecVertex.step FsmExecVertex.init FsmExecVertex.halt hneIH rfl edges
    (fun e he => hEdgeValid e he) hFlow.1 hFlow.2.1 hFlow.2.2
  let N := fsmRows.length
  have hN : N = path.length - 1 := by
    have h1 := hPerm.length_eq
    simp only [edges, List.length_map, List.length_finRange] at h1; exact h1
  -- Exact unique step indexing `gStep : Fin N → Fin (2^(m-2))`
  have hStepCnt : ∀ s : ℕ, ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (∃ e, whirVerFsmEdge W g = some e ∧ e.1.step = s)).length = if s < N then 1 else 0 := by
    intro s
    have h1 : ∀ l : List (Fin (2 ^ (m - 2))),
        (l.filter fun g => decide (∃ e, whirVerFsmEdge W g = some e ∧ e.1.step = s)).length =
        (((l.filterMap (whirVerFsmEdge W)).map fun e => (e.1, e.2.1)).filter fun e => decide (e.1.step = s)).length := by
      intro l; induction l with
      | nil => rfl
      | cons g tl ih =>
        simp only [List.filter_cons, List.filterMap_cons]
        cases hg : whirVerFsmEdge W g with
        | none =>
          have hne : ¬∃ e : FsmExecVertex × FsmExecVertex × MacroRow Goldilocks,
              (none : Option _) = some e ∧ e.1.step = s := by rintro ⟨_, h, _⟩; cases h
          rw [decide_eq_false hne]; exact ih
        | some e =>
          simp only [List.map_cons, List.filter_cons, Option.some.injEq, exists_eq_left']
          by_cases hs : e.1.step = s <;>
            simp only [hs, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih]
    rw [h1, (hPerm.filter (fun e => decide (e.1.step = s))).length_eq]
    have h2' : (((List.finRange (path.length - 1)).map fun k : Fin (path.length - 1) =>
        (path[k.val]'(by omega), path[k.val + 1]'(by omega))).filter fun e => decide (e.1.step = s)).length =
        ((List.finRange (path.length - 1)).filter fun k : Fin (path.length - 1) => decide (k.val = s)).length := by
      rw [List.filter_map, List.length_map]
      exact congrArg List.length (List.filter_congr fun k _ => by simp only [Function.comp_apply]; rw [hPStep k.val (by omega)])
    rw [h2', ← hN]
    by_cases hs : s < N
    · simp only [hs, ↓reduceIte]
      have hnd := (List.nodup_finRange N).filter (fun k : Fin N => decide (k.val = s))
      have heq : (List.finRange N).filter (fun k : Fin N => decide (k.val = s)) = [⟨s, hs⟩] := by
        cases hf : (List.finRange N).filter (fun k : Fin N => decide (k.val = s)) with
        | nil =>
          have hmem : (⟨s, hs⟩ : Fin N) ∈ (List.finRange N).filter (fun k : Fin N => decide (k.val = s)) :=
            List.mem_filter.mpr ⟨List.mem_finRange _, by simp⟩
          rw [hf] at hmem; cases hmem
        | cons a tl =>
          have haMem : a ∈ (List.finRange N).filter (fun k : Fin N => decide (k.val = s)) := by
            rw [hf]; exact List.mem_cons_self
          have ha : a = ⟨s, hs⟩ := Fin.ext (of_decide_eq_true (List.mem_filter.mp haMem).2)
          subst ha
          cases tl with
          | nil => rfl
          | cons b _ =>
            exfalso
            have hbMem : b ∈ (List.finRange N).filter (fun k : Fin N => decide (k.val = s)) := by
              rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self
            have hb : b = ⟨s, hs⟩ := Fin.ext (of_decide_eq_true (List.mem_filter.mp hbMem).2)
            subst hb; rw [hf] at hnd; exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
      rw [heq]; rfl
    · simp only [hs, ↓reduceIte]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro k _; simp only [decide_eq_true_eq]; omega
  have hStepEx : ∀ s : Fin N, ∃ g e, whirVerFsmEdge W g = some e ∧ e.1.step = s.val := fun s => by
    have hlen := hStepCnt s.val; simp only [s.isLt, ↓reduceIte] at hlen
    obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos (by rw [hlen]; decide : 0 < _)
    exact ⟨g, of_decide_eq_true (List.mem_filter.mp hg).2⟩
  let gStep : Fin N → Fin (2 ^ (m - 2)) := fun s => Classical.choose (hStepEx s)
  have hgStepSpec : ∀ s : Fin N, ∃ e, whirVerFsmEdge W (gStep s) = some e ∧ e.1.step = s.val :=
    fun s => Classical.choose_spec (hStepEx s)
  have hgStepUniq : ∀ g e, whirVerFsmEdge W g = some e → ∃ hs : e.1.step < N, g = gStep ⟨e.1.step, hs⟩ := by
    intro g e hge
    have hmem : g ∈ (List.finRange (2 ^ (m - 2))).filter fun g' =>
        decide (∃ e', whirVerFsmEdge W g' = some e' ∧ e'.1.step = e.1.step) :=
      List.mem_filter.mpr ⟨List.mem_finRange g, decide_eq_true ⟨e, hge, rfl⟩⟩
    have hpos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g' =>
        decide (∃ e', whirVerFsmEdge W g' = some e' ∧ e'.1.step = e.1.step)).length :=
      List.length_pos_of_mem hmem
    have hcnt := hStepCnt e.1.step
    have hs : e.1.step < N := by
      by_contra hn; simp only [hn, ↓reduceIte] at hcnt; rw [hcnt] at hpos; exact absurd hpos (by decide)
    simp only [hs, ↓reduceIte] at hcnt
    have hmem2 : gStep ⟨e.1.step, hs⟩ ∈ (List.finRange (2 ^ (m - 2))).filter fun g' =>
        decide (∃ e', whirVerFsmEdge W g' = some e' ∧ e'.1.step = e.1.step) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (hgStepSpec ⟨e.1.step, hs⟩)⟩
    rcases List.length_eq_one_iff.mp hcnt with ⟨x, hx⟩
    rw [hx] at hmem hmem2
    exact ⟨hs, (List.mem_singleton.mp hmem).trans (List.mem_singleton.mp hmem2).symm⟩
  have hRowOfStep_unique : ∀ e ∈ fsmRows, ∀ hs : e.1.step < N,
      whirVerFsmEdge W (gStep ⟨e.1.step, hs⟩) = some e := by
    intro e he hs
    rcases List.mem_filterMap.mp he with ⟨g, _, hge⟩
    obtain ⟨_, hEq⟩ := hgStepUniq g e hge; rwa [← hEq]
  -- Unique `s_Mem` row per address `a : Fin cfg.memSize`
  have hSMemEx : ∀ a : Fin cfg.memSize, ∃ g, whirVerRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a.val := fun a => by
    have hlen := hSMem.2 a.val; simp only [a.isLt, ↓reduceIte] at hlen
    obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos (by rw [hlen]; decide : 0 < _)
    exact ⟨g, of_decide_eq_true (List.mem_filter.mp hg).2⟩
  let gMem : Fin cfg.memSize → Fin (2 ^ (m - 2)) := fun a => Classical.choose (hSMemEx a)
  have hgMemSpec : ∀ a : Fin cfg.memSize, whirVerRowModeOf (W (gMem a)) = .sMem ∧ (W (gMem a) 0 0).toNat = a.val :=
    fun a => Classical.choose_spec (hSMemEx a)
  -- Define `offline_ram_mem_sound` arguments
  let hasAcc : Fin N → Bool := fun s => decide (wvMemEn (W (gStep s)) = 1)
  let isWr : Fin N → Bool := fun s => wvIsWr (W (gStep s))
  let addr : Fin N → ℕ := fun s => (wvMemAddrGl (W (gStep s))).toNat
  let prevTs : Fin N → ℕ := fun s => (W (gStep s) 2 10).toNat
  let oldV : Fin N → GoldilocksExt5 := fun s => wvMemOldV (W (gStep s))
  let newV : Fin N → GoldilocksExt5 := fun s => wvMemNewV (W (gStep s))
  let finalTs : Fin cfg.memSize → ℕ := fun a => (W (gMem a) 0 3).toNat
  let finalV : Fin cfg.memSize → GoldilocksExt5 := fun a =>
    ⟨W (gMem a) 0 7, W (gMem a) 0 8, W (gMem a) 0 9, W (gMem a) 0 10, W (gMem a) 0 11⟩
  have hStepVal : ∀ s : Fin N, (W (gStep s) 1 0).toNat = s.val := fun s => by
    obtain ⟨e, he, hst⟩ := hgStepSpec s
    have h1 : e.1.step = (W (gStep s) 1 0).toNat := by
      unfold whirVerFsmEdge at he; dsimp only at he
      cases hmd : whirVerRowModeOf (W (gStep s)) <;> rw [hmd] at he
      all_goals first | (cases he; done) | (cases Option.some.inj he; rfl)
    omega
  have hPropsS : ∀ s : Fin N,
      (wvMemEn (W (gStep s)) = 0 ∨ wvMemEn (W (gStep s)) = 1) ∧
      (isWr s = true → hasAcc s = true) ∧
      (hasAcc s = true → isWr s = false → newV s = oldV s) ∧
      (hasAcc s = true → prevTs s ≤ 2 ^ 24 → prevTs s ≤ s.val) ∧
      (∀ (acc : ℕ → GoldilocksExt5) (a : ℕ) (u : FsmExecVertex),
        whirVerMemStep u (W (gStep s)) acc a = if isWr s && addr s == a then newV s else acc a) := fun s => by
    obtain ⟨⟨u, v, w⟩, he, _⟩ := hgStepSpec s
    have hp := wv_row_mem_props C he
    have hwEq : w = W (gStep s) := (whirVerFsmEdge_lt he).2.2
    subst hwEq
    refine ⟨hp.1, fun hw => decide_eq_true (hp.2.1 hw), fun ha hnw => hp.2.2.1 (of_decide_eq_true ha) hnw,
      fun ha hptLe => by have := hp.2.2.2.1 (of_decide_eq_true ha) hptLe; rw [hStepVal s] at this; exact this,
      fun acc a u' => hp.2.2.2.2 acc a⟩
  -- Unit-multiplicity proof for `TAG_MEM` across the entire trace!
  have hUnitMem : ∀ it ∈ whirVerTraceBusItems cfg.phaseTable W ++
        negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?),
      it.2.1 = tagMem → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
    intro it hit htag
    rcases List.mem_append.mp hit with htr | hpub
    · rcases List.mem_flatMap.mp htr with ⟨g, _, hmem⟩
      unfold whirVerRowBusItems at hmem; dsimp only at hmem
      cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hmem
      · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hmem)
      · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hmem)
      · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hmem)
      · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hmem)
      · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hmem)
      · unfold fsmMathABusItems fsmHeaderBusItems at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
        all_goals try (dsimp only at htag; exact absurd htag (by decide))
        · rcases C.fsmMathA_memEn_bool hmd with h0 | h1
          · left; dsimp only; rw [h0]; decide
          · right; right; dsimp only; rw [h1]
        · rcases C.fsmMathA_memEn_bool hmd with h0 | h1
          · left; exact h0
          · right; left; exact h1
      · unfold fsmMerkleBusItems fsmHeaderBusItems at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
        all_goals try (dsimp only at htag; exact absurd htag (by decide))
        · rcases (C.fsmMerkle_memEn_bool hmd).1 with h0 | h1
          · left; dsimp only; rw [h0]; decide
          · right; right; dsimp only; rw [h1]
        · rcases (C.fsmMerkle_memEn_bool hmd).1 with h0 | h1
          · left; exact h0
          · right; left; exact h1
      · unfold fsmMathBBusItems fsmHeaderBusItems at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
        all_goals try (dsimp only at htag; exact absurd htag (by decide))
        · rcases C.fsmMathB_memEn_bool hmd with h0 | h1
          · left; dsimp only; rw [h0]; decide
          · right; right; dsimp only; rw [h1]
        · rcases C.fsmMathB_memEn_bool hmd with h0 | h1
          · left; exact h0
          · right; left; exact h1
      · unfold fsmChBusItems fsmHeaderBusItems at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (rfl | rfl | rfl | rfl | rfl | rfl) |
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        all_goals try (dsimp only at htag; exact absurd htag (by decide))
        · rcases C.fsmChOh_pair_bool hmd (k1 := ⟨2, by decide⟩) (k2 := ⟨10, by decide⟩) (by decide) with h0 | h1
          · left; dsimp only; rw [h0]; decide
          · right; right; dsimp only; rw [h1]
        · rcases C.fsmChOh_pair_bool hmd (k1 := ⟨2, by decide⟩) (k2 := ⟨10, by decide⟩) (by decide) with h0 | h1
          · left; exact h0
          · right; left; exact h1
      · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hmem)
      · unfold sMemBusItems at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem)
      · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem)
      · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem)
      · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem)
      · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hmem)
      · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hmem)
      · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hmem)
      · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hmem)
    · exfalso; rcases C.pubItems_tag hpub with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide)
  -- Exact `TAG_MEM` integer balance equation `hMemBal`!
  have hMemBal : ∀ (a ts : ℕ) (v : GoldilocksExt5),
      ((List.finRange cfg.memSize).filter fun i : Fin cfg.memSize => decide (i.val = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v)).length +
      ((List.finRange N).filter fun s : Fin N => decide (hasAcc s = true ∧ addr s = a ∧ s.val + 1 = ts ∧ newV s = v)).length =
      ((List.finRange cfg.memSize).filter fun i : Fin cfg.memSize => decide (i.val = a ∧ finalTs i = ts ∧ finalV i = v)).length +
      ((List.finRange N).filter fun s : Fin N => decide (hasAcc s = true ∧ addr s = a ∧ prevTs s = ts ∧ oldV s = v)).length := by
    intro a ts v
    by_cases hOrd : a < Goldilocks.order ∧ ts < Goldilocks.order
    · let tup : List Goldilocks := [Goldilocks.ofNat a, Goldilocks.ofNat ts, v.c0, v.c1, v.c2, v.c3, v.c4]
      have h0 : glNetFlowInt (whirVerTraceBusItems cfg.phaseTable W ++
          negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
          tagMem tup = 0 :=
        glBus_netFlowInt_eq_zero C.hwt C.hBal C.bus_length_lt tagMem (by decide) tup rfl
          (fun it hit ht _ => hUnitMem it hit ht)
      rw [wv_glNetFlowInt_append] at h0; unfold whirVerTraceBusItems at h0; rw [wv_glNetFlowInt_flatMap] at h0
      have hpub0 : glNetFlowInt (negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
          tagMem tup = 0 :=
        wv_glNetFlowInt_eq_zero_of_all_ne_tag fun it hit => by
          rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
      rw [hpub0, add_zero] at h0
      have hTupEq : ∀ (ag tsg : Goldilocks) (e : GoldilocksExt5),
          [ag, tsg, e.c0, e.c1, e.c2, e.c3, e.c4] = tup ↔
          ag.toNat = a ∧ tsg.toNat = ts ∧ e = v := fun ag tsg e => by
        dsimp only [tup]; simp only [List.cons.injEq, and_true]
        constructor
        · rintro ⟨ha, ht, e0, e1, e2, e3, e4⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [← gl_toNat_ofNat_self ag] at ha; exact gl_ofNat_inj_of_lt (Goldilocks.toNat_lt_order _) hOrd.1 ha
          · rw [← gl_toNat_ofNat_self tsg] at ht; exact gl_ofNat_inj_of_lt (Goldilocks.toNat_lt_order _) hOrd.2 ht
          · cases e; cases v; simp_all
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨(gl_toNat_ofNat_self ag).symm, (gl_toNat_ofNat_self tsg).symm, rfl, rfl, rfl, rfl, rfl⟩
      have hFsmTwo : ∀ (g : Fin (2 ^ (m - 2))) (en ag o0 o1 o2 o3 o4 n0 n1 n2 n3 n4 : Goldilocks)
          (tail : List GlBusItem),
          (whirVerFsmEdge W g).isSome = true →
          (en = 0 ∨ en = 1) → en = wvMemEn (W g) → ag = wvMemAddrGl (W g) →
          (⟨o0, o1, o2, o3, o4⟩ : GoldilocksExt5) = wvMemOldV (W g) →
          (⟨n0, n1, n2, n3, n4⟩ : GoldilocksExt5) = wvMemNewV (W g) →
          (∀ it ∈ tail, it.2.1 ≠ tagMem) →
          glNetFlowInt ((-en, tagMem, [ag, W g 2 10, o0, o1, o2, o3, o4]) ::
              (en, tagMem, [ag, W g 1 0 + 1, n0, n1, n2, n3, n4]) :: tail) tagMem tup =
            (if (whirVerFsmEdge W g).isSome = true ∧ wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
                (W g 1 0).toNat + 1 = ts ∧ wvMemNewV (W g) = v then (1 : ℤ) else 0) -
            (if (whirVerFsmEdge W g).isSome = true ∧ wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
                (W g 2 10).toNat = ts ∧ wvMemOldV (W g) = v then (1 : ℤ) else 0) := by
        intro g en ag o0 o1 o2 o3 o4 n0 n1 n2 n3 n4 tail hsome hbo hen hag heo henew htail
        obtain ⟨e, hge⟩ := Option.isSome_iff_exists.mp hsome
        have hStLt : (W g 1 0).toNat < 2 ^ 24 := by
          have hp := (whirVer_fsmRow_pre_header C hge).2.1
          unfold whirVerFsmEdge at hge; dsimp only at hge
          cases hmd' : whirVerRowModeOf (W g) <;> rw [hmd'] at hge
          all_goals first | (cases hge; done) | (cases Option.some.inj hge; exact hp)
        have hTs1 : (W g 1 0 + 1).toNat = (W g 1 0).toNat + 1 := by
          have hE : W g 1 0 + 1 = Goldilocks.ofNat ((W g 1 0).toNat + 1) := toZMod_injective (by
            rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, wv_gl_toZMod_eq_natCast_toNat]
            push_cast; rfl)
          rw [hE, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
        rw [glNetFlowInt_cons, glNetFlowInt_cons, wv_glNetFlowInt_eq_zero_of_all_ne_tag htail, add_zero]
        dsimp only
        rw [hsome, ← hen, ← hag, ← heo, ← henew]
        rcases hbo with h0' | h1'
        · rw [h0']
          simp only [show -(0 : Goldilocks) = 0 by decide, show ((0 : Goldilocks) = 1) = False by decide,
            wv_glSignInt_zero, ite_self, false_and, true_and, ↓reduceIte, add_zero, sub_zero]
        · rw [h1']
          have hT1 := hTupEq ag (W g 2 10) ⟨o0, o1, o2, o3, o4⟩
          have hT2 := hTupEq ag (W g 1 0 + 1) ⟨n0, n1, n2, n3, n4⟩
          rw [hTs1] at hT2
          simp only [true_and, hT1, hT2, wv_glSignInt_one, wv_glSignInt_neg_one]
          exact wv_neg_add_ite _ _
      have hRowFlow : ∀ g : Fin (2 ^ (m - 2)),
          glNetFlowInt (whirVerRowBusItems cfg.phaseTable W g) tagMem tup =
          (if whirVerRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v then (1 : ℤ) else 0) -
          (if whirVerRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
              (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v then (1 : ℤ) else 0) +
          (if (whirVerFsmEdge W g).isSome = true ∧ wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
              (W g 1 0).toNat + 1 = ts ∧ wvMemNewV (W g) = v then (1 : ℤ) else 0) -
          (if (whirVerFsmEdge W g).isSome = true ∧ wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
              (W g 2 10).toNat = ts ∧ wvMemOldV (W g) = v then (1 : ℤ) else 0) := fun g => by
        have hother : ∀ {l : List GlBusItem}, (∀ it ∈ l, it.2.1 ≠ tagMem) →
            glNetFlowInt l tagMem tup = 0 := fun hne => wv_glNetFlowInt_eq_zero_of_all_ne_tag hne
        have hHdr0 : ∀ (en yn : Fin 5 → Goldilocks),
            glNetFlowInt (fsmHeaderBusItems (W g) en yn) tagMem tup = 0 := fun _ _ =>
          hother fun it hi => by
            unfold fsmHeaderBusItems at hi
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
        unfold whirVerRowBusItems; dsimp only
        cases hmd : whirVerRowModeOf (W g)
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hi)]
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hi)]
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hi)]
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hi)]
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hi)]
        · -- `.sFsmMathA`
          unfold fsmMathABusItems; rw [wv_glNetFlowInt_append, hHdr0, zero_add]
          have hsm0 : (if WhirVerRowMode.sFsmMathA = .sMem ∧ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v then (1 : ℤ) else 0) -
              (if WhirVerRowMode.sFsmMathA = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
                (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v then (1 : ℤ) else 0) = 0 := by simp
          rw [hsm0, zero_add]
          exact hFsmTwo g _ _ _ _ _ _ _ _ _ _ _ _ _ (whirVerFsmEdge_some_iff.mpr (Or.inl hmd)) (C.fsmMathA_memEn_bool hmd)
            (by unfold wvMemEn; rw [hmd]) (by unfold wvMemAddrGl; rw [hmd])
            (by unfold wvMemOldV; rw [hmd]) (by unfold wvMemNewV; rw [hmd]; rfl)
            (fun it hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (dsimp only; decide))
        · -- `.sFsmMerkle`
          unfold fsmMerkleBusItems; rw [wv_glNetFlowInt_append, hHdr0, zero_add]
          have hsm0 : (if WhirVerRowMode.sFsmMerkle = .sMem ∧ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v then (1 : ℤ) else 0) -
              (if WhirVerRowMode.sFsmMerkle = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
                (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v then (1 : ℤ) else 0) = 0 := by simp
          rw [hsm0, zero_add]
          exact hFsmTwo g _ _ _ _ _ _ _ _ _ _ _ _ _ (whirVerFsmEdge_some_iff.mpr (Or.inr (Or.inr (Or.inl hmd))))
            (C.fsmMerkle_memEn_bool hmd).1
            (by unfold wvMemEn; rw [hmd]) (by unfold wvMemAddrGl; rw [hmd])
            (by unfold wvMemOldV; rw [hmd]; rfl) (by unfold wvMemNewV; rw [hmd]; rfl)
            (fun it hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl <;> (dsimp only; decide))
        · -- `.sFsmMathB`
          unfold fsmMathBBusItems; rw [wv_glNetFlowInt_append, hHdr0, zero_add]
          have hsm0 : (if WhirVerRowMode.sFsmMathB = .sMem ∧ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v then (1 : ℤ) else 0) -
              (if WhirVerRowMode.sFsmMathB = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
                (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v then (1 : ℤ) else 0) = 0 := by simp
          rw [hsm0, zero_add]
          exact hFsmTwo g _ _ _ _ _ _ _ _ _ _ _ _ _ (whirVerFsmEdge_some_iff.mpr (Or.inr (Or.inl hmd)))
            (C.fsmMathB_memEn_bool hmd)
            (by unfold wvMemEn; rw [hmd]) (by unfold wvMemAddrGl; rw [hmd])
            (by unfold wvMemOldV; rw [hmd]; rfl) (by unfold wvMemNewV wvMemOldV; rw [hmd]; rfl)
            (fun it hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> (dsimp only; decide))
        · -- `.sFsmCh`
          unfold fsmChBusItems; rw [wv_glNetFlowInt_append, hHdr0, zero_add]
          have hsm0 : (if WhirVerRowMode.sFsmCh = .sMem ∧ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v then (1 : ℤ) else 0) -
              (if WhirVerRowMode.sFsmCh = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
                (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v then (1 : ℤ) else 0) = 0 := by simp
          rw [hsm0, zero_add]
          exact hFsmTwo g _ _ _ _ _ _ _ _ _ _ _ _ _ (whirVerFsmEdge_some_iff.mpr (Or.inr (Or.inr (Or.inr hmd))))
            (C.fsmChOh_pair_bool hmd (k1 := ⟨2, by decide⟩) (k2 := ⟨10, by decide⟩) (by decide))
            (by unfold wvMemEn; rw [hmd]) (by unfold wvMemAddrGl; rw [hmd])
            (by unfold wvMemOldV; rw [hmd]) (by unfold wvMemNewV; rw [hmd])
            (fun it hi => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hi)]
        · -- `.sMem`
          have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; unfold sMemBusItems
          have hT0 := hTupEq (W g 0 0) 0 GoldilocksExt5.zero
          have hTF := hTupEq (W g 0 0) (W g 0 3) ⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩
          change [W g 0 0, 0, 0, 0, 0, 0, 0] = tup ↔ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v at hT0
          simp only [glNetFlowInt_cons, show glNetFlowInt [] tagMem tup = 0 from rfl,
            show tagMemInit ≠ tagMem by decide, show tagXor ≠ tagMem by decide,
            Bool.false_eq_true, false_and, true_and, ↓reduceIte,
            wv_glSignInt_one, wv_glSignInt_neg_one, add_zero, zero_add, sub_zero, hT0, hTF]
          exact wv_pos_add_neg_ite _ _
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hi)]
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (dPackBusItems_inTags _) (by decide) hi)]
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (dChainBusItems_inTags _) (by decide) hi)]
        · have hno : (whirVerFsmEdge W g).isSome = false := by unfold whirVerFsmEdge; dsimp only; rw [hmd]; rfl
          rw [hno]; simp [hother (fun _ hi => glBusInTags_ne (dPubBusItems_inTags _) (by decide) hi)]
      have hSumSplit : ∀ (l : List (Fin (2 ^ (m - 2)))) (f1 f2 f3 f4 : Fin (2 ^ (m - 2)) → ℤ),
          (l.map fun g => f1 g - f2 g + f3 g - f4 g).sum =
          (l.map f1).sum - (l.map f2).sum + (l.map f3).sum - (l.map f4).sum := by
        intro l f1 f2 f3 f4; induction l with
        | nil => simp
        | cons x tl ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      have hmapEq : (List.finRange (2 ^ (m - 2))).map (fun g => glNetFlowInt (whirVerRowBusItems cfg.phaseTable W g) tagMem tup) =
          (List.finRange (2 ^ (m - 2))).map (fun g =>
            (if whirVerRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v then (1 : ℤ) else 0) -
            (if whirVerRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
                (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v then (1 : ℤ) else 0) +
            (if (whirVerFsmEdge W g).isSome = true ∧ wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
                (W g 1 0).toNat + 1 = ts ∧ wvMemNewV (W g) = v then (1 : ℤ) else 0) -
            (if (whirVerFsmEdge W g).isSome = true ∧ wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
                (W g 2 10).toNat = ts ∧ wvMemOldV (W g) = v then (1 : ℤ) else 0)) :=
        List.map_congr_left fun g _ => hRowFlow g
      rw [hmapEq, hSumSplit] at h0
      rw [wv_list_sum_ite_one, wv_list_sum_ite_one, wv_list_sum_ite_one, wv_list_sum_ite_one] at h0
      -- Biject `Fin cfg.memSize ↔ {g | sMem}` and `Fin N ↔ {g | (whirVerFsmEdge W g).isSome = true}`
      have hBij : ∀ {K : ℕ} (toG : Fin K → Fin (2 ^ (m - 2)))
          (invP : Fin (2 ^ (m - 2)) → Bool)
          (hImg : ∀ i, invP (toG i) = true)
          (hInj : ∀ i j, toG i = toG j → i = j)
          (hSurj : ∀ g, invP g = true → ∃ i, toG i = g)
          (f : Fin (2 ^ (m - 2)) → Bool),
          ((List.finRange (2 ^ (m - 2))).filter fun g => invP g && f g).length =
          ((List.finRange K).filter fun i => f (toG i)).length := by
        intro K toG invP hImg hInj hSurj f
        have hperm : ((List.finRange (2 ^ (m - 2))).filter fun g => invP g && f g).Perm
            (((List.finRange K).filter fun i => f (toG i)).map toG) := by
          refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
            (((List.nodup_finRange _).filter _).map fun _ _ h => hInj _ _ h)).mpr fun g => ?_
          simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_map, Bool.and_eq_true]
          constructor
          · rintro ⟨hi, hf⟩; obtain ⟨i, rfl⟩ := hSurj g hi; exact ⟨i, hf, rfl⟩
          · rintro ⟨i, hf, rfl⟩; exact ⟨hImg i, hf⟩
        rw [hperm.length_eq, List.length_map]
      have hgMemInj : ∀ i j : Fin cfg.memSize, gMem i = gMem j → i = j := fun i j heq => by
        apply Fin.ext; have h1 := (hgMemSpec i).2; have h2 := (hgMemSpec j).2; rw [heq] at h1; omega
      have hgMemSurj : ∀ g, decide (whirVerRowModeOf (W g) = .sMem) = true → ∃ i : Fin cfg.memSize, gMem i = g := by
        intro g hg
        have hmd := of_decide_eq_true hg
        have hcnt := hSMem.2 (W g 0 0).toNat
        have hmem : g ∈ (List.finRange (2 ^ (m - 2))).filter fun g' =>
            decide (whirVerRowModeOf (W g') = .sMem ∧ (W g' 0 0).toNat = (W g 0 0).toNat) :=
          List.mem_filter.mpr ⟨List.mem_finRange g, decide_eq_true ⟨hmd, rfl⟩⟩
        have hpos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g' =>
            decide (whirVerRowModeOf (W g') = .sMem ∧ (W g' 0 0).toNat = (W g 0 0).toNat)).length :=
          List.length_pos_of_mem hmem
        have haLt : (W g 0 0).toNat < cfg.memSize := by
          by_contra hn; simp only [hn, ↓reduceIte] at hcnt; rw [hcnt] at hpos; exact absurd hpos (by decide)
        simp only [haLt, ↓reduceIte] at hcnt
        have hmem2 : gMem ⟨(W g 0 0).toNat, haLt⟩ ∈ (List.finRange (2 ^ (m - 2))).filter fun g' =>
            decide (whirVerRowModeOf (W g') = .sMem ∧ (W g' 0 0).toNat = (W g 0 0).toNat) :=
          List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (hgMemSpec ⟨(W g 0 0).toNat, haLt⟩)⟩
        rcases List.length_eq_one_iff.mp hcnt with ⟨x, hx⟩
        rw [hx] at hmem hmem2
        exact ⟨⟨(W g 0 0).toNat, haLt⟩, (List.mem_singleton.mp hmem2).trans (List.mem_singleton.mp hmem).symm⟩
      have hgStepInj : ∀ i j : Fin N, gStep i = gStep j → i = j := fun i j heq => by
        apply Fin.ext; have h1 := hStepVal i; have h2 := hStepVal j; rw [heq] at h1; omega
      have hgStepSurj : ∀ g, (whirVerFsmEdge W g).isSome = true → ∃ i : Fin N, gStep i = g := fun g hg => by
        obtain ⟨e, hge⟩ := Option.isSome_iff_exists.mp hg
        obtain ⟨hs, heq⟩ := hgStepUniq g e hge; exact ⟨⟨e.1.step, hs⟩, heq.symm⟩
      have hB1 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (whirVerRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v)).length =
          ((List.finRange cfg.memSize).filter fun i : Fin cfg.memSize =>
            decide (i.val = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v)).length := by
        have hrew : ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide (whirVerRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v)) =
            ((List.finRange (2 ^ (m - 2))).filter fun g =>
              decide (whirVerRowModeOf (W g) = .sMem) && decide ((W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v)) :=
          List.filter_congr fun g _ => by simp
        rw [hrew]
        refine (hBij gMem (fun g => decide (whirVerRowModeOf (W g) = .sMem))
          (fun i => decide_eq_true (hgMemSpec i).1) hgMemInj hgMemSurj
          (fun g => decide ((W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v))).trans ?_
        exact congrArg List.length (List.filter_congr fun i _ => by simp [(hgMemSpec i).2])
      have hB2 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (whirVerRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
            (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v)).length =
          ((List.finRange cfg.memSize).filter fun i : Fin cfg.memSize =>
            decide (i.val = a ∧ finalTs i = ts ∧ finalV i = v)).length := by
        have hrew : ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide (whirVerRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
              (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v)) =
            ((List.finRange (2 ^ (m - 2))).filter fun g =>
              decide (whirVerRowModeOf (W g) = .sMem) && decide ((W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
                (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v)) :=
          List.filter_congr fun g _ => by simp
        rw [hrew]
        refine (hBij gMem (fun g => decide (whirVerRowModeOf (W g) = .sMem))
          (fun i => decide_eq_true (hgMemSpec i).1) hgMemInj hgMemSurj
          (fun g => decide ((W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
            (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v))).trans ?_
        exact congrArg List.length (List.filter_congr fun i _ => by simp [finalTs, finalV, (hgMemSpec i).2])
      have hB3 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide ((whirVerFsmEdge W g).isSome = true ∧ wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
            (W g 1 0).toNat + 1 = ts ∧ wvMemNewV (W g) = v)).length =
          ((List.finRange N).filter fun s : Fin N =>
            decide (hasAcc s = true ∧ addr s = a ∧ s.val + 1 = ts ∧ newV s = v)).length := by
        have hrew : ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide ((whirVerFsmEdge W g).isSome = true ∧ wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
              (W g 1 0).toNat + 1 = ts ∧ wvMemNewV (W g) = v)) =
            ((List.finRange (2 ^ (m - 2))).filter fun g =>
              (whirVerFsmEdge W g).isSome && decide (wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
                (W g 1 0).toNat + 1 = ts ∧ wvMemNewV (W g) = v)) :=
          List.filter_congr fun g _ => by cases (whirVerFsmEdge W g).isSome <;> simp
        rw [hrew]
        refine (hBij gStep (fun g => (whirVerFsmEdge W g).isSome)
          (fun i => by obtain ⟨e, he, _⟩ := hgStepSpec i; simp [he]) hgStepInj hgStepSurj
          (fun g => decide (wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
            (W g 1 0).toNat + 1 = ts ∧ wvMemNewV (W g) = v))).trans ?_
        exact congrArg List.length (List.filter_congr fun s _ => by simp [hasAcc, addr, newV, hStepVal s])
      have hB4 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide ((whirVerFsmEdge W g).isSome = true ∧ wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
            (W g 2 10).toNat = ts ∧ wvMemOldV (W g) = v)).length =
          ((List.finRange N).filter fun s : Fin N =>
            decide (hasAcc s = true ∧ addr s = a ∧ prevTs s = ts ∧ oldV s = v)).length := by
        have hrew : ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide ((whirVerFsmEdge W g).isSome = true ∧ wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
              (W g 2 10).toNat = ts ∧ wvMemOldV (W g) = v)) =
            ((List.finRange (2 ^ (m - 2))).filter fun g =>
              (whirVerFsmEdge W g).isSome && decide (wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
                (W g 2 10).toNat = ts ∧ wvMemOldV (W g) = v)) :=
          List.filter_congr fun g _ => by cases (whirVerFsmEdge W g).isSome <;> simp
        rw [hrew]
        refine (hBij gStep (fun g => (whirVerFsmEdge W g).isSome)
          (fun i => by obtain ⟨e, he, _⟩ := hgStepSpec i; simp [he]) hgStepInj hgStepSurj
          (fun g => decide (wvMemEn (W g) = 1 ∧ (wvMemAddrGl (W g)).toNat = a ∧
            (W g 2 10).toNat = ts ∧ wvMemOldV (W g) = v))).trans ?_
        exact congrArg List.length (List.filter_congr fun s _ => by simp [hasAcc, addr, prevTs, oldV])
      rw [hB1, hB2, hB3, hB4] at h0; omega
    · -- `a ≥ Goldilocks.order ∨ ts ≥ Goldilocks.order`: ALL 4 filter lists are empty!
      have he1 : ((List.finRange cfg.memSize).filter fun i : Fin cfg.memSize =>
          decide (i.val = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro i _; simp only [decide_eq_true_eq]
        rintro ⟨rfl, rfl, _⟩; exact hOrd ⟨by unfold Goldilocks.order; omega, by unfold Goldilocks.order; decide⟩
      have he2 : ((List.finRange N).filter fun s : Fin N =>
          decide (hasAcc s = true ∧ addr s = a ∧ s.val + 1 = ts ∧ newV s = v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro s _; simp only [decide_eq_true_eq]
        rintro ⟨_, rfl, rfl, _⟩
        obtain ⟨e, he, hst⟩ := hgStepSpec s
        have hlt := (whirVer_fsmRow_pre_header C he).2.1
        exact hOrd ⟨Goldilocks.toNat_lt_order _, by unfold Goldilocks.order; omega⟩
      have he3 : ((List.finRange cfg.memSize).filter fun i : Fin cfg.memSize =>
          decide (i.val = a ∧ finalTs i = ts ∧ finalV i = v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro i _; simp only [decide_eq_true_eq]
        rintro ⟨rfl, rfl, _⟩
        exact hOrd ⟨by unfold Goldilocks.order; omega, Goldilocks.toNat_lt_order _⟩
      have he4 : ((List.finRange N).filter fun s : Fin N =>
          decide (hasAcc s = true ∧ addr s = a ∧ prevTs s = ts ∧ oldV s = v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro s _; simp only [decide_eq_true_eq]
        rintro ⟨_, rfl, rfl, _⟩
        exact hOrd ⟨Goldilocks.toNat_lt_order _, Goldilocks.toNat_lt_order _⟩
      rw [he1, he2, he3, he4]
  -- Invoke `offline_ram_mem_sound` + `replay_reads_noop`!
  have hMemBal' : ∀ (a ts : ℕ) (v : GoldilocksExt5),
      (if a < cfg.memSize ∧ ts = 0 ∧ v = GoldilocksExt5.zero then (1 : ℕ) else 0) +
      ((List.finRange N).filter fun s : Fin N => decide (hasAcc s = true ∧ addr s = a ∧ s.val + 1 = ts ∧ newV s = v)).length =
      ((List.finRange cfg.memSize).filter fun i : Fin cfg.memSize => decide (i.val = a ∧ finalTs i = ts ∧ finalV i = v)).length +
      ((List.finRange N).filter fun s : Fin N => decide (hasAcc s = true ∧ addr s = a ∧ prevTs s = ts ∧ oldV s = v)).length := by
    intro a ts v
    have hInitCnt : ((List.finRange cfg.memSize).filter fun i : Fin cfg.memSize =>
        decide (i.val = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v)).length =
        if a < cfg.memSize ∧ ts = 0 ∧ v = GoldilocksExt5.zero then 1 else 0 := by
      split_ifs with hc
      · have hfeq : ((List.finRange cfg.memSize).filter fun i : Fin cfg.memSize =>
            decide (i.val = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v)) =
            ((List.finRange cfg.memSize).filter fun i : Fin cfg.memSize => i == ⟨a, hc.1⟩) := by
          refine List.filter_congr fun i _ => ?_
          by_cases hi : i = ⟨a, hc.1⟩
          · subst hi; simp [hc.2.1, hc.2.2]
          · have hne : i.val ≠ a := fun h => hi (Fin.ext h)
            simp [hne, hi]
        rw [hfeq, ← List.count_eq_length_filter, List.Nodup.count (a := ⟨a, hc.1⟩) (List.nodup_finRange cfg.memSize)]
        simp [List.mem_finRange]
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro i _; simp only [decide_eq_true_eq]
        rintro ⟨rfl, rfl, rfl⟩; exact hc ⟨i.isLt, rfl, rfl⟩
    rw [← hInitCnt]; exact hMemBal a ts v
  have hprevLeS : ∀ s : Fin N, hasAcc s = true → prevTs s ≤ s.val := fun s ha => by
    have hbalS := hMemBal' (addr s) (prevTs s) (oldV s)
    have hrPos : 0 < ((List.finRange N).filter fun t : Fin N =>
        decide (hasAcc t = true ∧ addr t = addr s ∧ prevTs t = prevTs s ∧ oldV t = oldV s)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange s, decide_eq_true ⟨ha, rfl, rfl, rfl⟩⟩)
    have hptLe : prevTs s ≤ 2 ^ 24 := by
      split_ifs at hbalS with hinit
      · omega
      · obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos (by omega :
            0 < ((List.finRange N).filter fun t : Fin N =>
              decide (hasAcc t = true ∧ addr t = addr s ∧ t.val + 1 = prevTs s ∧ newV t = oldV s)).length)
        have htEq : t.val + 1 = prevTs s := (of_decide_eq_true (List.mem_filter.mp ht).2).2.2.1
        obtain ⟨e', he', hst'⟩ := hgStepSpec t
        have hlt' : t.val < 2 ^ 24 := hst' ▸ (whirVer_fsmRow_pre_header C he').2.1
        omega
    exact (hPropsS s).2.2.2.1 ha hptLe
  obtain ⟨hAddrLtS, hOldEq⟩ := offline_ram_mem_sound GoldilocksExt5.zero cfg.memSize N
    hasAcc addr prevTs oldV newV hprevLeS finalTs finalV hMemBal'
  have hWritesOnly := replay_reads_noop GoldilocksExt5.zero N hasAcc isWr addr oldV newV
    (fun s h => (hPropsS s).2.1 h) (fun s h1 h2 => (hPropsS s).2.2.1 h1 h2) hOldEq
  refine ⟨?_, ?_⟩
  · intro g e hge hen
    obtain ⟨hs, hEq⟩ := hgStepUniq g e hge
    have h1 := hAddrLtS ⟨e.1.step, hs⟩ (by dsimp only [hasAcc]; rw [← hEq]; exact decide_eq_true hen)
    dsimp only [addr] at h1; rwa [← hEq] at h1
  · intro hist u v w hmem hlen hhist
    rcases List.mem_filterMap.mp hmem with ⟨g, _, hge⟩
    obtain ⟨hs, hEq⟩ := hgStepUniq g (u, v, w) hge
    have hwEq : w = W (gStep ⟨u.step, hs⟩) := by rw [← hEq]; exact (whirVerFsmEdge_lt hge).2.2
    have hMemAtEq : ∀ a : ℕ,
        (hist.foldl (fun acc e => whirVerMemStep e.1 e.2.2 acc) (fun _ => GoldilocksExt5.zero)) a =
        (List.finRange u.step).foldl (fun acc k =>
          let sk : Fin N := ⟨k.val, lt_trans k.isLt hs⟩
          if isWr sk && addr sk == a then newV sk else acc) GoldilocksExt5.zero := fun a => by
      have hEval : ∀ (l : List (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks))
          (init : ℕ → GoldilocksExt5),
          (l.foldl (fun acc e => whirVerMemStep e.1 e.2.2 acc) init) a =
          l.foldl (fun acc e => whirVerMemStep e.1 e.2.2 (fun _ => acc) a) (init a) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons e tl ih =>
          intro init; rw [List.foldl_cons, List.foldl_cons, ih]; congr 1
      rw [hEval]
      have hMapEq : hist = (List.finRange u.step).map fun k : Fin u.step =>
          hist[k.val]'(by omega) :=
        List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by simp
      have hFoldMap : ∀ (l : List (Fin u.step)) (init : GoldilocksExt5),
          (l.map fun k : Fin u.step => hist[k.val]'(by omega)).foldl
            (fun acc e => whirVerMemStep e.1 e.2.2 (fun _ => acc) a) init =
          l.foldl (fun (acc : GoldilocksExt5) (k : Fin u.step) =>
            let sk : Fin N := ⟨k.val, lt_trans k.isLt hs⟩
            if isWr sk && addr sk == a then newV sk else acc) init := by
        intro l; induction l with
        | nil => intro _; simp only [List.map_nil, List.foldl_nil]
        | cons k tl ih =>
          intro init
          simp only [List.map_cons, List.foldl_cons]
          have hkSpec := hhist k.val (by omega)
          have hwk : (hist[k.val]'(by omega)).2.2 = W (gStep ⟨k.val, lt_trans k.isLt hs⟩) := by
            have h1 := hRowOfStep_unique (hist[k.val]'(by omega)) hkSpec.1 (by rw [hkSpec.2]; exact lt_trans k.isLt hs)
            have h2 : gStep ⟨(hist[k.val]'(by omega)).1.step, by rw [hkSpec.2]; exact lt_trans k.isLt hs⟩ =
                gStep ⟨k.val, lt_trans k.isLt hs⟩ := by congr 1; exact Fin.ext hkSpec.2
            rw [h2] at h1; exact (whirVerFsmEdge_lt h1).2.2
          rw [hwk, (hPropsS ⟨k.val, lt_trans k.isLt hs⟩).2.2.2.2 (fun _ => init) a]
          exact ih _
      conv_lhs => rw [hMapEq]
      exact hFoldMap (List.finRange u.step) GoldilocksExt5.zero
    have hOldAt : wvMemEn w = 1 →
        (hist.foldl (fun acc e => whirVerMemStep e.1 e.2.2 acc) (fun _ => GoldilocksExt5.zero)) (wvMemAddrGl w).toNat =
        wvMemOldV w := fun hen => by
      have haS : hasAcc ⟨u.step, hs⟩ = true := by dsimp only [hasAcc]; rw [← hwEq]; exact decide_eq_true hen
      have h1 := hOldEq ⟨u.step, hs⟩ haS
      rw [hWritesOnly u.step (Nat.le_of_lt hs) (addr ⟨u.step, hs⟩)] at h1
      have haddrW : addr ⟨u.step, hs⟩ = (wvMemAddrGl w).toNat := by dsimp only [addr]; rw [← hwEq]
      have holdW : oldV ⟨u.step, hs⟩ = wvMemOldV w := by dsimp only [oldV]; rw [← hwEq]
      rw [hMemAtEq (wvMemAddrGl w).toNat, ← haddrW, ← holdW]
      exact h1.symm
    have hModeOf := C.mode_iff (gStep ⟨u.step, hs⟩)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hsMa hEn
      have hmd : whirVerRowModeOf w = .sFsmMathA := hwEq ▸ hModeOf.2.2.2.2.2.2.2.2.2.1.mp (hwEq ▸ hsMa)
      have h := hOldAt (by unfold wvMemEn; rw [hmd]; exact hEn)
      unfold wvMemAddrGl wvMemOldV at h; rw [hmd] at h; exact h
    · intro hsMb hEn
      have hmd : whirVerRowModeOf w = .sFsmMathB := hwEq ▸ hModeOf.2.2.2.2.2.2.2.2.2.2.2.1.mp (hwEq ▸ hsMb)
      have h := hOldAt (by unfold wvMemEn; rw [hmd]; exact hEn)
      unfold wvMemAddrGl wvMemOldV at h; rw [hmd] at h; exact h
    · intro hsMk hEn
      have hmd : whirVerRowModeOf w = .sFsmMerkle := hwEq ▸ hModeOf.2.2.2.2.2.2.2.2.2.2.1.mp (hwEq ▸ hsMk)
      have h := hOldAt (by unfold wvMemEn; rw [hmd]; exact hEn)
      unfold wvMemAddrGl wvMemOldV at h; rw [hmd] at h; exact h
    · intro hsCh h10
      have hmd : whirVerRowModeOf w = .sFsmCh := hwEq ▸ hModeOf.2.2.2.2.2.2.2.2.2.2.2.2.1.mp (hwEq ▸ hsCh)
      obtain ⟨_, k0, hk1, hk0⟩ := C.fsmChOh_oneHot (hwEq ▸ hmd)
      have hk10 : k0 = ⟨10, by decide⟩ := by
        by_contra hne; have hz := hk0 ⟨10, by decide⟩ (Ne.symm hne); rw [← hwEq, h10] at hz; exact absurd hz (by decide)
      have h20 : fsmChOh w ⟨2, by decide⟩ = 0 := by rw [hwEq]; exact hk0 ⟨2, by decide⟩ (by rw [hk10]; decide)
      have hen : wvMemEn w = 1 := by unfold wvMemEn; rw [hmd, h20, h10]; exact wv_gl_zero_add_one
      have h := hOldAt hen
      unfold wvMemAddrGl wvMemOldV at h; rw [hmd] at h
      have haddrEq : w 1 18 + w 0 5 + Goldilocks.ofNat 256 * w 0 6 =
          w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6) := toZMod_injective (by
        rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_add,
            Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_fieldOfNat]; ring)
      rwa [haddrEq] at h

/-- Factored 5-chip `addr < cfg.memSize` bounds from `whirVer_offline_ram_sound`. -/
private theorem whirVer_ram_addr_bounds {m : ℕ}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {cfg : WhirVerConfig}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    {g : Fin (2 ^ (m - 2))} {e : FsmExecVertex × FsmExecVertex × MacroRow Goldilocks}
    (hRam : wvMemEn (W g) = 1 → (wvMemAddrGl (W g)).toNat < cfg.memSize) :
    (whirVerRowModeOf (W g) = .sFsmMathA → (1 : Goldilocks) - W g 1 2 = 1 →
      (W g 1 18 + W g 1 19 * W g 1 5).toNat < cfg.memSize) ∧
    (whirVerRowModeOf (W g) = .sFsmMathB → W g 2 14 + W g 2 15 + W g 2 16 + W g 2 17 = 1 →
      (W g 1 18 + (W g 2 14 + W g 2 15 + W g 2 17) * W g 1 4 + W g 2 16 * W g 1 5).toNat < cfg.memSize) ∧
    (whirVerRowModeOf (W g) = .sFsmMerkle → W g 2 14 + W g 2 15 + W g 2 17 + W g 2 18 = 1 →
      (W g 1 18 + W g 1 19 * W g 1 5).toNat < cfg.memSize) ∧
    (whirVerRowModeOf (W g) = .sFsmCh → fsmChOh (W g) ⟨2, by decide⟩ = 1 →
      (W g 1 18).toNat < cfg.memSize) ∧
    (whirVerRowModeOf (W g) = .sFsmCh → fsmChOh (W g) ⟨10, by decide⟩ = 1 →
      (W g 1 18 + (W g 0 5 + fieldOfNat 256 * W g 0 6)).toNat < cfg.memSize) := by
  have _ := e
  refine ⟨fun hmd hen => ?_, fun hmd hen => ?_, fun hmd hen => ?_, fun hmd h2 => ?_, fun hmd h10 => ?_⟩
  · have h := hRam (by unfold wvMemEn; rw [hmd]; exact hen)
    unfold wvMemAddrGl at h; rw [hmd] at h; exact h
  · have h := hRam (by unfold wvMemEn; rw [hmd]; exact hen)
    unfold wvMemAddrGl at h; rw [hmd] at h; exact h
  · have h := hRam (by unfold wvMemEn; rw [hmd]; exact hen)
    unfold wvMemAddrGl at h; rw [hmd] at h; exact h
  · obtain ⟨_, k0, _, hk0⟩ := C.fsmChOh_oneHot hmd
    have hk2 : k0 = ⟨2, by decide⟩ := by
      by_contra hne; rw [hk0 ⟨2, by decide⟩ (Ne.symm hne)] at h2; exact absurd h2 (by decide)
    have h10 : fsmChOh (W g) ⟨10, by decide⟩ = 0 := hk0 ⟨10, by decide⟩ (by rw [hk2]; decide)
    have hch := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
    have h11 : selFsmCh (W g) * fsmChOh (W g) ⟨2, by decide⟩ = 1 := by rw [hch, h2]; exact wv_gl_one_mul_one
    have hw5 : W g 0 5 = 0 := gl_mul_eq_zero_of_one h11 (C.hFsmChRes g _ (by
      unfold fsmChResiduals
      exact List.mem_append_right _ (wv_list_mem_at 20 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))
    have hw6 : W g 0 6 = 0 := gl_mul_eq_zero_of_one h11 (C.hFsmChRes g _ (by
      unfold fsmChResiduals
      exact List.mem_append_right _ (wv_list_mem_at 21 (by simp only [List.length_cons, List.length_nil]; decide) rfl)))
    have h := hRam (by unfold wvMemEn; rw [hmd, h2, h10]; exact wv_gl_one_add_zero)
    unfold wvMemAddrGl at h; rw [hmd, hw5, hw6] at h
    have hEq : W g 1 18 + 0 + Goldilocks.ofNat 256 * 0 = W g 1 18 := toZMod_injective (by
      simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero])
    rwa [hEq] at h
  · obtain ⟨_, k0, _, hk0⟩ := C.fsmChOh_oneHot hmd
    have hk10 : k0 = ⟨10, by decide⟩ := by
      by_contra hne; rw [hk0 ⟨10, by decide⟩ (Ne.symm hne)] at h10; exact absurd h10 (by decide)
    have h2 : fsmChOh (W g) ⟨2, by decide⟩ = 0 := hk0 ⟨2, by decide⟩ (by rw [hk10]; decide)
    have h := hRam (by unfold wvMemEn; rw [hmd, h2, h10]; exact wv_gl_zero_add_one)
    unfold wvMemAddrGl at h; rw [hmd] at h
    have hEq : W g 1 18 + W g 0 5 + Goldilocks.ofNat 256 * W g 0 6 =
        W g 1 18 + (W g 0 5 + fieldOfNat 256 * W g 0 6) := toZMod_injective (by
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_add,
          Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_fieldOfNat]; ring)
    rwa [hEq] at h

/-- **Machine-Checked PCC Discharge of `WhirVerDagPushOk W dag`:**
Whenever `checkDagPushSafe cfg.phaseTable cfg.memSize cert = true` and `DagOutputsOutside dag 16 349`,
every concrete execution encoded in a valid `WhirVerAirBusCtx` unconditionally satisfies
`WhirVerDagPushOk W dag` (all `opChDagPush` writes stay inside `[16, 349)` and never collide),
completely eliminating the unbounded `¬ WhirVerDagPushOk W dag` disjunct! -/
theorem whirVer_dagPushOk_of_checkDagPushSafe {m : ℕ}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {cfg : WhirVerConfig}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (hValid : cfg.isValid = true) (hPhWf : phaseTableWellFormed cfg.phaseTable)
    (cert : DagPushCert) (hSafe : checkDagPushSafe cfg.phaseTable cfg.memSize cert = true)
    (dag : Array DagEntry) (hDagOut : DagOutputsOutside dag 16 349) :
    WhirVerDagPushOk W dag := by
  classical
  let fsmRows := (List.finRange (2 ^ (m - 2))).filterMap (whirVerFsmEdge W)
  let edges := fsmRows.map fun e => (e.1, e.2.1)
  have hFlow := whirVer_fsmExec_flow_sound C
  have hRamAll := whirVer_offline_ram_sound C hValid
  have htblLe := (whirVerConfig_isValid_unpack hValid).2.2.2.2.2.2
  have hEdgeValid : ∀ e ∈ edges, e.1 ≠ FsmExecVertex.halt ∧ (e.2 = FsmExecVertex.halt ∨ e.2.step = e.1.step + 1) := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hm, rfl⟩
    rcases List.mem_filterMap.mp hm with ⟨g, _, hge⟩
    have hp := whirVer_fsmRow_pre_header C hge
    exact ⟨hp.2.2.2.1, hp.2.2.2.2.2.1⟩
  have hneIH : FsmExecVertex.init ≠ FsmExecVertex.halt := by
    intro h; have := congrArg FsmExecVertex.st h
    dsimp [FsmExecVertex.init, FsmExecVertex.halt, fsmHaltSentinel, pcHaltSentinel] at this; omega
  obtain ⟨path, h2, hP0, hPLast, hPStep, hPerm⟩ := dag_flow_zero_ghost_exec
    FsmExecVertex.step FsmExecVertex.init FsmExecVertex.halt hneIH rfl edges
    (fun e he => hEdgeValid e he) hFlow.1 hFlow.2.1 hFlow.2.2
  let N := path.length - 1
  have hStepCnt : ∀ s : ℕ, ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (∃ e, whirVerFsmEdge W g = some e ∧ e.1.step = s)).length = if s < N then 1 else 0 := by
    intro s
    have h1 : ∀ l : List (Fin (2 ^ (m - 2))),
        (l.filter fun g => decide (∃ e, whirVerFsmEdge W g = some e ∧ e.1.step = s)).length =
        (((l.filterMap (whirVerFsmEdge W)).map fun e => (e.1, e.2.1)).filter fun e => decide (e.1.step = s)).length := by
      intro l; induction l with
      | nil => rfl
      | cons g tl ih =>
        simp only [List.filter_cons, List.filterMap_cons]
        cases hg : whirVerFsmEdge W g with
        | none =>
          have hne : ¬∃ e : FsmExecVertex × FsmExecVertex × MacroRow Goldilocks,
              (none : Option _) = some e ∧ e.1.step = s := by rintro ⟨_, h, _⟩; cases h
          rw [decide_eq_false hne]; exact ih
        | some e =>
          simp only [List.map_cons, List.filter_cons, Option.some.injEq, exists_eq_left']
          by_cases hs : e.1.step = s <;>
            simp only [hs, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih]
    rw [h1, (hPerm.filter (fun e => decide (e.1.step = s))).length_eq]
    have h2' : (((List.finRange (path.length - 1)).map fun k : Fin (path.length - 1) =>
        (path[k.val]'(by omega), path[k.val + 1]'(by omega))).filter fun e => decide (e.1.step = s)).length =
        ((List.finRange (path.length - 1)).filter fun k : Fin (path.length - 1) => decide (k.val = s)).length := by
      rw [List.filter_map, List.length_map]
      exact congrArg List.length (List.filter_congr fun k _ => by simp only [Function.comp_apply]; rw [hPStep k.val (by omega)])
    rw [h2']
    change ((List.finRange N).filter fun k : Fin N => decide (k.val = s)).length = if s < N then 1 else 0
    by_cases hs : s < N
    · simp only [hs, ↓reduceIte]
      have hnd := (List.nodup_finRange N).filter (fun k : Fin N => decide (k.val = s))
      have heq : (List.finRange N).filter (fun k : Fin N => decide (k.val = s)) = [⟨s, hs⟩] := by
        cases hf : (List.finRange N).filter (fun k : Fin N => decide (k.val = s)) with
        | nil =>
          have hmem : (⟨s, hs⟩ : Fin N) ∈ (List.finRange N).filter (fun k : Fin N => decide (k.val = s)) :=
            List.mem_filter.mpr ⟨List.mem_finRange _, by simp⟩
          rw [hf] at hmem; cases hmem
        | cons a tl =>
          have haMem : a ∈ (List.finRange N).filter (fun k : Fin N => decide (k.val = s)) := by
            rw [hf]; exact List.mem_cons_self
          have ha : a = ⟨s, hs⟩ := Fin.ext (of_decide_eq_true (List.mem_filter.mp haMem).2)
          subst ha
          cases tl with
          | nil => rfl
          | cons b _ =>
            exfalso
            have hbMem : b ∈ (List.finRange N).filter (fun k : Fin N => decide (k.val = s)) := by
              rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self
            have hb : b = ⟨s, hs⟩ := Fin.ext (of_decide_eq_true (List.mem_filter.mp hbMem).2)
            subst hb; rw [hf] at hnd; exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
      rw [heq]; rfl
    · simp only [hs, ↓reduceIte]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro k _; simp only [decide_eq_true_eq]; omega
  have hPathRow : ∀ k : Fin N,
      ∃ g, whirVerFsmEdge W g = some (path[k.val]'(by omega), path[k.val + 1]'(by omega), W g) := fun k => by
    have hmem : (path[k.val]'(by omega), path[k.val + 1]'(by omega)) ∈ edges :=
      hPerm.mem_iff.mpr (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    rcases List.mem_map.mp hmem with ⟨⟨u, v, w⟩, hm, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases List.mem_filterMap.mp hm with ⟨g, _, hge⟩
    have hwEq : w = W g := (whirVerFsmEdge_lt hge).2.2
    exact ⟨g, hwEq ▸ hge⟩
  let gStep : Fin N → Fin (2 ^ (m - 2)) := fun k => Classical.choose (hPathRow k)
  have hgStepSpec : ∀ k : Fin N,
      whirVerFsmEdge W (gStep k) = some (path[k.val]'(by omega), path[k.val + 1]'(by omega), W (gStep k)) :=
    fun k => Classical.choose_spec (hPathRow k)
  have hgStepUniq : ∀ g u v w, whirVerFsmEdge W g = some (u, v, w) →
      ∃ (hk : u.step < N),
        g = gStep ⟨u.step, hk⟩ ∧ u = path[u.step]'(by omega) ∧
        v = path[u.step + 1]'(by omega) ∧ w = W g := by
    intro g u v w hge
    have hmem : (u, v) ∈ edges :=
      List.mem_map.mpr ⟨(u, v, w), List.mem_filterMap.mpr ⟨g, List.mem_finRange g, hge⟩, rfl⟩
    rcases List.mem_map.mp (hPerm.mem_iff.mp hmem) with ⟨k, _, heq⟩
    rcases Prod.mk.inj heq with ⟨hu, hv⟩
    have hks : u.step = k.val := by rw [← hu]; exact hPStep k.val (by omega)
    have hk : u.step < N := by omega
    have hStepG : gStep ⟨u.step, hk⟩ = g := by
      have hcnt := hStepCnt u.step
      simp only [hk, ↓reduceIte] at hcnt
      have hm1 : g ∈ (List.finRange (2 ^ (m - 2))).filter fun g' =>
          decide (∃ e, whirVerFsmEdge W g' = some e ∧ e.1.step = u.step) :=
        List.mem_filter.mpr ⟨List.mem_finRange g, decide_eq_true ⟨(u, v, w), hge, rfl⟩⟩
      have hm2 : gStep ⟨u.step, hk⟩ ∈ (List.finRange (2 ^ (m - 2))).filter fun g' =>
          decide (∃ e, whirVerFsmEdge W g' = some e ∧ e.1.step = u.step) :=
        List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true
          ⟨_, hgStepSpec ⟨u.step, hk⟩, hPStep u.step (by omega)⟩⟩
      rcases List.length_eq_one_iff.mp hcnt with ⟨x, hx⟩
      rw [hx] at hm1 hm2
      exact (List.mem_singleton.mp hm2).trans (List.mem_singleton.mp hm1).symm
    refine ⟨hk, hStepG.symm, ?_, ?_, (whirVerFsmEdge_lt hge).2.2⟩
    · exact hu.symm.trans (by congr 1; exact hks.symm)
    · exact hv.symm.trans (by congr 1; omega)
  -- Chronological step-by-step memory prefix
  let rowOf : ℕ → FsmExecVertex × FsmExecVertex × MacroRow Goldilocks := fun k =>
    if hk : k < N then (path[k]'(by omega), path[k + 1]'(by omega), W (gStep ⟨k, hk⟩))
    else (FsmExecVertex.init, FsmExecVertex.halt, fun _ _ => 0)
  let histOf : ℕ → List (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks) := fun k =>
    (List.range k).map rowOf
  let memAt : ℕ → ℕ → GoldilocksExt5 := fun k =>
    (histOf k).foldl (fun acc e => whirVerMemStep e.1 e.2.2 acc) (fun _ => GoldilocksExt5.zero)
  have hMemAtSucc : ∀ k : Fin N,
      memAt (k.val + 1) = whirVerMemStep (path[k.val]'(by omega)) (W (gStep k)) (memAt k.val) := fun k => by
    dsimp only [memAt, histOf]
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, rowOf, k.isLt, ↓reduceDIte]
  have hScalarAt : ∀ k : Fin N,
      ((path[k.val + 1]'(by omega)).st = fsmHaltSentinel ∧
        cfg.phaseTable[(path[k.val]'(by omega)).st]!.op = opFsmHaltAccept) ∨
      FsmScalarStep cfg.memSize cfg.phaseTable[(path[k.val]'(by omega)).st]!
        (FsmSnap.ofFsmState
          { step := (path[k.val]'(by omega)).step, st := (path[k.val]'(by omega)).st,
            idx := (path[k.val]'(by omega)).idx, j := (path[k.val]'(by omega)).j,
            a0 := (path[k.val]'(by omega)).a0, a1 := (path[k.val]'(by omega)).a1,
            e := (path[k.val]'(by omega)).e, y := (path[k.val]'(by omega)).y,
            mem := memAt k.val })
        (FsmSnap.ofFsmState
          { step := (path[k.val + 1]'(by omega)).step, st := (path[k.val + 1]'(by omega)).st,
            idx := (path[k.val + 1]'(by omega)).idx, j := (path[k.val + 1]'(by omega)).j,
            a0 := (path[k.val + 1]'(by omega)).a0, a1 := (path[k.val + 1]'(by omega)).a1,
            e := (path[k.val + 1]'(by omega)).e, y := (path[k.val + 1]'(by omega)).y,
            mem := memAt (k.val + 1) }) := fun k => by
    have hge := hgStepSpec k
    have hAB := whirVer_ram_addr_bounds C
      (e := (path[k.val]'(by omega), path[k.val + 1]'(by omega), W (gStep k)))
      (hRamAll.1 (gStep k) _ hge)
    have hmc := hRamAll.2 (histOf k.val) (path[k.val]'(by omega)) (path[k.val + 1]'(by omega)) (W (gStep k))
      (List.mem_filterMap.mpr ⟨gStep k, List.mem_finRange _, hge⟩)
      (by dsimp only [histOf]; rw [List.length_map, List.length_range, hPStep k.val (by omega)])
      (fun j hj => by
        have hjk : j < k.val := by dsimp only [histOf] at hj; rw [List.length_map, List.length_range] at hj; exact hj
        have hget : (histOf k.val)[j]'hj = rowOf j := by
          dsimp only [histOf]; rw [List.getElem_map, List.getElem_range]
        rw [hget]
        have hjN : j < N := by omega
        simp only [rowOf, hjN, ↓reduceDIte]
        exact ⟨List.mem_filterMap.mpr ⟨gStep ⟨j, hjN⟩, List.mem_finRange _, hgStepSpec ⟨j, hjN⟩⟩,
               hPStep j (by omega)⟩)
    rw [hMemAtSucc k]
    exact whirVer_fsmRow_scalarStep_noDag C hValid hPhWf hge (memAt k.val)
      hAB.1 hAB.2.1 hAB.2.2.1 hAB.2.2.2.1 hAB.2.2.2.2
      hmc.1 hmc.2.1 hmc.2.2.1 hmc.2.2.2
  -- Build the `M := N - 1` scalar trace `snap : Fin (M + 1) → FsmSnap` and invoke `checkDagPushSafe_sound`!
  let M := N - 1
  let snap : Fin (M + 1) → FsmSnap := fun k =>
    let u := path[k.val]'(by omega)
    FsmSnap.ofFsmState
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memAt k.val }
  have hInit : snap 0 = FsmSnap.init := by
    simp only [snap, Fin.val_zero, hP0]; rfl
  have hSteps : ∀ t : Fin M,
      (snap t.castSucc).st < cfg.phaseTable.size ∧
      (snap t.succ).st < cfg.phaseTable.size ∧
      FsmScalarStep cfg.memSize cfg.phaseTable[(snap t.castSucc).st]! (snap t.castSucc) (snap t.succ) := fun t => by
    have htN : t.val < N := by omega
    have ht1N : t.val + 1 < N := by omega
    have hst0 : (path[t.val]'(by omega)).st < cfg.phaseTable.size :=
      whirVer_fsm_st_lt_size C hValid (gStep ⟨t.val, htN⟩) _ (hgStepSpec ⟨t.val, htN⟩)
    have hst1 : (path[t.val + 1]'(by omega)).st < cfg.phaseTable.size :=
      whirVer_fsm_st_lt_size C hValid (gStep ⟨t.val + 1, ht1N⟩) _ (hgStepSpec ⟨t.val + 1, ht1N⟩)
    refine ⟨hst0, hst1, ?_⟩
    rcases hScalarAt ⟨t.val, htN⟩ with ⟨hHalt, _⟩ | hSc
    · exfalso
      dsimp only at hHalt
      unfold fsmHaltSentinel pcHaltSentinel at hHalt
      unfold phaseLutSize at htblLe
      omega
    · exact hSc
  obtain ⟨hSafeBounds, hSafeInj⟩ := checkDagPushSafe_sound hSafe snap hInit hSteps
  -- Every `.sFsmCh` `opChDagPush` row `g` maps to a unique step `t : Fin M` with matching `p0 + j`!
  have hPushStep : ∀ g : Fin (2 ^ (m - 2)),
      whirVerRowModeOf (W g) = .sFsmCh → fsmChOh (W g) ⟨11, by decide⟩ = 1 →
      ∃ t : Fin M,
        g = gStep ⟨t.val, by omega⟩ ∧
        cfg.phaseTable[(snap t.castSucc).st]!.op = opChDagPush ∧
        W g 1 18 + W g 1 4 = cfg.phaseTable[(snap t.castSucc).st]!.p0.add (snap t.castSucc).j := by
    intro g hmd h11
    obtain ⟨⟨u, v, w⟩, hge⟩ := Option.isSome_iff_exists.mp
      (whirVerFsmEdge_some_iff.mpr (Or.inr (Or.inr (Or.inr hmd))))
    obtain ⟨hkN, hgEq, huEq, hvEq, hwEq⟩ := hgStepUniq g u v w hge
    have hdr := whirVer_fsmRow_header_sound C hValid hPhWf hge
    obtain ⟨k0, _, hk0, hopW⟩ := fsmCh_oh_op_eq C hmd
    have hk11 : k0 = ⟨11, by decide⟩ := by
      by_contra hne; rw [hk0 ⟨11, by decide⟩ (Ne.symm hne)] at h11; exact absurd h11 (by decide)
    have hOpOrd : cfg.phaseTable[u.st]!.op < Goldilocks.order := by
      have := hdr.hop_lt; unfold Goldilocks.order; omega
    have hOp30 : cfg.phaseTable[u.st]!.op = opChDagPush := by
      have h1 := gl_ofNat_inj_of_lt hOpOrd (by have := k0.isLt; unfold opChPubIo Goldilocks.order; omega)
        (hdr.hwOp.symm.trans (hwEq ▸ hopW))
      rw [h1, hk11]; rfl
    have huLtM : u.step < M := by
      by_contra hNotLt
      have huLast : u.step = N - 1 := by omega
      have hvHalt : v = FsmExecVertex.halt := by
        rw [hvEq]
        have hi : u.step + 1 = path.length - 1 := by omega
        simp only [hi]; exact hPLast
      have hvSt : (path[u.step + 1]'(by omega)).st = fsmHaltSentinel := by
        rw [← hvEq, hvHalt]; rfl
      rcases hScalarAt ⟨u.step, hkN⟩ with ⟨_, hOp17⟩ | hSc
      · rw [← huEq, hOp30] at hOp17; exact absurd hOp17 (by decide)
      · unfold FsmScalarStep at hSc
        rw [← huEq, hOp30] at hSc; dsimp only [opChDagPush] at hSc
        have hNxt : (path[u.step + 1]'(by omega)).st = cfg.phaseTable[u.st]!.nxt := hSc.1
        rw [hvSt] at hNxt
        exact absurd hNxt.symm (Nat.ne_of_lt hdr.hnxt_lt)
    let t : Fin M := ⟨u.step, huLtM⟩
    refine ⟨t, hgEq, ?_, ?_⟩
    · simp only [snap, FsmSnap.ofFsmState, t, Fin.val_castSucc]; rw [← huEq]; exact hOp30
    · simp only [snap, FsmSnap.ofFsmState, t, Fin.val_castSucc]
      rw [← huEq, gl_add_eq, ← hdr.hwP0, hwEq]
      have hjEq : u.j = W g 1 4 := by
        unfold whirVerFsmEdge at hge; dsimp only at hge; rw [hmd] at hge
        cases Option.some.inj hge; rfl
      rw [hjEq]
  refine ⟨fun g hmd h11 => ?_, fun g1 g2 hmd1 h11_1 hmd2 h11_2 hEqSum => ?_⟩
  · obtain ⟨t, _, hOp, hSum⟩ := hPushStep g hmd h11
    obtain ⟨hLo, hHi⟩ := hSafeBounds t hOp
    rw [← hSum] at hLo hHi
    refine ⟨by unfold dagInvSentinel; omega, fun i hi => ?_⟩
    have hO := hDagOut i hi
    cases hEntry : dag[i]'hi with
    | const reg _ => rw [hEntry] at hO; omega
    | ops g0 g1 => rw [hEntry] at hO; omega
  · obtain ⟨t1, hg1, hOp1, hSum1⟩ := hPushStep g1 hmd1 h11_1
    obtain ⟨t2, hg2, hOp2, hSum2⟩ := hPushStep g2 hmd2 h11_2
    have htEq : t1 = t2 := hSafeInj t1 t2 hOp1 hOp2 (hSum1.symm.trans (hEqSum.trans hSum2))
    have hgEq : g1 = g2 := by rw [hg1, hg2, htEq]
    rw [hgEq]

/-- **Complete `WhirVerAirBusCtx` → Concrete `ChronWhirVerAirTrace` Extraction:**
Works uniformly for BOTH direct (`hop4aVk? = none`) AND bridged (`hop4aVk? = some h4a`) `Hop 4`/`4a`/`4b`! -/
noncomputable def whirVerAirBusCtx_extract_trace {m : ℕ}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {cfg : WhirVerConfig}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (hValid : cfg.isValid = true) (hPhWf : phaseTableWellFormed cfg.phaseTable)
    (dag : Array DagEntry) (hSsa : DagEntriesSsa dag) (hPushOk : WhirVerDagPushOk W dag)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hNoColl : ¬ BadWhirVerDagHash W dag) :
    ChronWhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg dag where
  cfgValid := hValid
  packTable := packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0)
  b2Table := b2TableOfTrace W
  dagRegs := dagRegsOfTrace W dag
  dagSat := (C.dag_and_ext5_sound dag hSsa hPushOk hCfgLen hCfgDig hNoColl).1
  fsmRows := (List.finRange (2 ^ (m - 2))).filterMap (whirVerFsmEdge W)
  fsm_flow_init := (whirVer_fsmExec_flow_sound C).1
  fsm_flow_halt := (whirVer_fsmExec_flow_sound C).2.1
  fsm_flow_mid := (whirVer_fsmExec_flow_sound C).2.2
  fsmRows_valid := fun e he => by
    rcases List.mem_filterMap.mp he with ⟨g, _, hge⟩
    have hAB := whirVer_ram_addr_bounds C (e := e) ((whirVer_offline_ram_sound C hValid).1 g e hge)
    exact ⟨whirVer_fsmRow_header_sound C hValid hPhWf hge,
      whirVer_fsmRow_chip_base C hValid hPhWf dag hSsa hPushOk hCfgLen hCfgDig hNoColl hge
        hAB.1 hAB.2.1 hAB.2.2.1 hAB.2.2.2.1 hAB.2.2.2.2⟩
  mem_consistent := (whirVer_offline_ram_sound C hValid).2

/-! ## 2. End-to-End Transparent `Hop 4` / `Hop 4a` Extraction (`verifyBoundHop4TransparentForWhirVerWith`) -/

private theorem hop4WhirVerSignedPubEntriesOpt_len_le (cfg : WhirVerConfig)
    (innerVk claim hop3Vk : Digest64) (hop4aVk? : Option Digest64) :
    (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?).size ≤ 32 := by
  unfold hop4WhirVerSignedPubEntriesOpt whirVerBoundaryEntries digest64SignedPubEntries digest64PubIoTuples
  cases hop4aVk? <;> simp

private theorem hop4WhirVerSignedPubEntriesOpt_tags (cfg : WhirVerConfig)
    (innerVk claim hop3Vk : Digest64) (hop4aVk? : Option Digest64) :
    ∀ e ∈ (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?).toList,
      e.tag = tagRomChain ∨ e.tag = tagMemInit ∨ e.tag = tagFsmExec ∨ e.tag = tagPubIo := by
  intro e he
  unfold hop4WhirVerSignedPubEntriesOpt whirVerBoundaryEntries at he
  simp only [Array.toList_append, List.mem_append] at he
  have hDig : ∀ (b : ℕ) (d : Digest64), e ∈ (digest64SignedPubEntries b d).toList → e.tag = tagPubIo := by
    intro b d hd; unfold digest64SignedPubEntries at hd; rw [Array.toList_map] at hd
    rcases List.mem_map.mp hd with ⟨_, _, rfl⟩; rfl
  rcases he with (((h1 | h2) | h3) | h4) | (h5 | h6)
  · exact Or.inr (Or.inr (Or.inr (hDig 0 innerVk h1)))
  · exact Or.inr (Or.inr (Or.inr (hDig 4 claim h2)))
  · exact Or.inr (Or.inr (Or.inr (hDig 8 hop3Vk h3)))
  · cases hop4aVk? with
    | none => simp at h4
    | some h4a => exact Or.inr (Or.inr (Or.inr (hDig 12 h4a h4)))
  · exact Or.inr (Or.inr (Or.inr (hDig romIoBaseFixed cfg.innerDagDigest64 h5)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Explicit quantified non-WHIR bad event for a transparent `Hop 4` / `Hop 4a` `WhirVerAir`
transcript `(W, wit, den0, chain)`: union of `BadShiftBatchTrans`, `BadOuterAirTrans`,
`BadGkrTransChain`, `BadLogUpAlpha`, `BadLogUpBeta`, and `BadWhirVerDagHash`. -/
def BadWhirVerAirTransTranscript {H : WhirHashOracle} {p : WhirParams}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {outer : OuterAirTransparentResult}
    (dag : Array DagEntry)
    (W : Fin (2 ^ (p.logNumRows - 2)) → MacroRow Goldilocks)
    (wit : AirSectionTransWitness H evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable)
      p (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
      (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) outer)
    (den0 : GoldilocksExt5)
    (chain : GkrTransChain 0 (gkrLayerSchedule (p.logNumRows + 2)).toList
      #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen) : Prop :=
  BadShiftBatchTrans wit.hm W (macroRowToModel wit.wCur) (shiftInToModel wit.wShift)
    (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.zHi)
    wit.z0.toModel wit.z1.toModel wit.muA.toModel wit.muB.toModel wit.muC.toModel wit.muD.toModel
    wit.gammaSh.toModel wit.trSh ∨
  BadOuterAirTrans whirVerAirResidualCount
    (whirVerAirEvalFn W wit.zeta)
    (whirVerLeafNumFn cfg.phaseTable W wit.alphaLu wit.betaBus (wit.rLu.extract 0 4))
    (whirVerLeafDenFn cfg.phaseTable W wit.alphaLu wit.betaBus (wit.rLu.extract 0 4))
    (whirVerResRowsFn W)
    wit.vNum.toModel wit.vDen.toModel
    (Qrom.arrayToFinExt5 (p.logNumRows - 2) (wit.rLu.extract 4 wit.rLu.size))
    (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.tauHi)
    wit.zeta.toModel wit.lamNum.toModel wit.lamDen.toModel wit.trAir ∨
  BadGkrTransChain chain
    (castCube (by simp [(gkrLayerSchedule_valid (p.logNumRows + 2)).2])
      (flattenLeafTable (by have := wit.hm; omega) (whirVerLeafNumTable cfg.phaseTable wit.alphaLu wit.betaBus W)))
    (castCube (by simp [(gkrLayerSchedule_valid (p.logNumRows + 2)).2])
      (flattenLeafTable (by have := wit.hm; omega) (whirVerLeafDenTable cfg.phaseTable wit.alphaLu wit.betaBus W))) ∨
  BadLogUpAlpha
    ((whirVerTraceBusItems cfg.phaseTable W).map GlBusItem.toModel ++
      negSignedPubBusItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    wit.alphaLu.toModel ∨
  BadLogUpBeta
    ((whirVerTraceBusItems cfg.phaseTable W).map GlBusItem.toModel ++
      negSignedPubBusItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    wit.alphaLu.toModel wit.betaBus.toModel ∨
  BadWhirVerDagHash W dag

/-- **Master Transparent `Hop 4` / `Hop 4a` Boundary 1 Extraction Theorem:**
Whenever `verifyBoundHop4TransparentForWhirVerWith` accepts with `p.logNumRows ≤ 27`,
a committed transparent WHIR opening `ExistsValidWhirOpeningTransparent`, well-formed
`phaseTableWellFormed cfg.phaseTable`, certified static `OP_CH_DAG_PUSH` safety
`checkDagPushSafe cfg.phaseTable cfg.memSize cert = true`, and SSA DAG `DagEntriesSsa dag`
with `DagOutputsOutside dag 16 349`:
EITHER `BadWhirVerAirTransTranscript` occurs on the extracted base-field trace `W`,
OR **`W` directly constructs a concrete `ChronWhirVerAirTrace (hop4PubIoMapOpt ...) cfg dag`**! -/
theorem extract_whirVerAirTrace_of_verifyBoundHop4Transparent
    {H : WhirHashOracle} {D : WhirQromX → Option WhirQromY} {p : WhirParams} {rc0 : WhirMCA.WhirRoundCert}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {env : ByteArray} (dag : Array DagEntry) (cert : DagPushCert)
    (hmLe : p.logNumRows ≤ 27) (hd : rc0.cert.d ≤ rc0.cert.thrLo)
    (hPhWf : phaseTableWellFormed cfg.phaseTable)
    (hSafe : checkDagPushSafe cfg.phaseTable cfg.memSize cert = true)
    (hSsa : DagEntriesSsa dag) (hDagOut : DagOutputsOutside dag 16 349)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hAccept : verifyBoundHop4TransparentForWhirVerWith H cfg p
      innerVk claim hop3Vk env hop4aVk? = true)
    (hOpen : ∀ (airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      unpackAirEnvelope env .transparent = some (airSection, whirBody) →
      verifyWhirVerAirSectionTransparentWith H cfg.phaseTable p
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) airSection = some outer →
      extractWhirRoot0 whirBody = some outer.root0 →
      Cryptix.CertiWHIR.verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody = true →
      ExistsValidWhirOpeningTransparent D p rc0 outer.zWhir outer.targets outer.root0) :
    ∃ (outer : OuterAirTransparentResult)
      (W : Fin (2 ^ (p.logNumRows - 2)) → MacroRow Goldilocks)
      (wit : AirSectionTransWitness H evalWhirVerBankedAirResidual
        (evalWhirVer16LogupLeaves cfg.phaseTable) p
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) outer)
      (den0 : GoldilocksExt5)
      (chain : GkrTransChain 0 (gkrLayerSchedule (p.logNumRows + 2)).toList
        #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
      BadWhirVerAirTransTranscript dag W wit den0 chain ∨
      Nonempty (ChronWhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg dag) := by
  obtain ⟨_, _, _, hCfgValid, airSection, whirBody, outer, hUnp, hAir, hRoot, hWhir⟩ :=
    verifyBoundHop4TransparentForWhirVerWith_binds_root0_and_whir H cfg p
      innerVk claim hop3Vk env hop4aVk? hAccept
  obtain ⟨wit⟩ := verifyAirSectionTransparentWithSpec_unpack _ _ _ _ _ _ _ _ hAir
  obtain ⟨den0, hdenNe, _, ⟨chain⟩⟩ := verifyGkrLogupTransparentWith_unpack _ _ _ _ _ _ _ _ _ _ wit.hgkr
  have hOp := hOpen airSection whirBody outer hUnp hAir hRoot hWhir
  obtain ⟨W, hWtargets⟩ := extract_baseField_trace_transparent (by have := wit.hm; omega) hd hOp
  refine ⟨outer, W, wit, den0, chain, ?_⟩
  by_cases hBad : BadWhirVerAirTransTranscript dag W wit den0 chain
  · exact Or.inl hBad
  · right
    have hNotSh : ¬ BadShiftBatchTrans wit.hm W (macroRowToModel wit.wCur) (shiftInToModel wit.wShift)
        (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.zHi)
        wit.z0.toModel wit.z1.toModel wit.muA.toModel wit.muB.toModel wit.muC.toModel wit.muD.toModel
        wit.gammaSh.toModel wit.trSh := fun h => hBad (Or.inl h)
    have hNotAir : ¬ BadOuterAirTrans whirVerAirResidualCount
        (whirVerAirEvalFn W wit.zeta)
        (whirVerLeafNumFn cfg.phaseTable W wit.alphaLu wit.betaBus (wit.rLu.extract 0 4))
        (whirVerLeafDenFn cfg.phaseTable W wit.alphaLu wit.betaBus (wit.rLu.extract 0 4))
        (whirVerResRowsFn W)
        wit.vNum.toModel wit.vDen.toModel
        (Qrom.arrayToFinExt5 (p.logNumRows - 2) (wit.rLu.extract 4 wit.rLu.size))
        (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.tauHi)
        wit.zeta.toModel wit.lamNum.toModel wit.lamDen.toModel wit.trAir :=
      fun h => hBad (Or.inr (Or.inl h))
    have hNotGkr : ¬ BadGkrTransChain chain
        (castCube (by simp [(gkrLayerSchedule_valid (p.logNumRows + 2)).2])
          (flattenLeafTable (by have := wit.hm; omega) (whirVerLeafNumTable cfg.phaseTable wit.alphaLu wit.betaBus W)))
        (castCube (by simp [(gkrLayerSchedule_valid (p.logNumRows + 2)).2])
          (flattenLeafTable (by have := wit.hm; omega) (whirVerLeafDenTable cfg.phaseTable wit.alphaLu wit.betaBus W))) :=
      fun h => hBad (Or.inr (Or.inr (Or.inl h)))
    have hNotAlpha : ¬ BadLogUpAlpha
        ((whirVerTraceBusItems cfg.phaseTable W).map GlBusItem.toModel ++
          negSignedPubBusItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
        wit.alphaLu.toModel := fun h => hBad (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hNotBeta : ¬ BadLogUpBeta
        ((whirVerTraceBusItems cfg.phaseTable W).map GlBusItem.toModel ++
          negSignedPubBusItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
        wit.alphaLu.toModel wit.betaBus.toModel := fun h => hBad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hNotDag : ¬ BadWhirVerDagHash W dag :=
      fun h => hBad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    obtain ⟨hwCur, hwShift⟩ := shiftBatch_extract_transparent wit.hm
      (fun c => by simpa [Qrom.arrayToFinExt5] using hWtargets c)
      wit.hShChk wit.hShChals wit.hShClm hNotSh
    have hrSlotSz : (wit.rLu.extract 0 4).size = 4 := by simp [Array.size_extract, wit.hrLuSz]; have := wit.hm; omega
    obtain ⟨hRes0, hvN, hvD⟩ := whirVer_outer_air_extract_transparent cfg.phaseTable W
      wit.alphaLu wit.betaBus wit.vNum wit.vDen wit.zeta wit.lamNum wit.lamDen
      (wit.rLu.extract 0 4) hrSlotSz
      (Qrom.arrayToFinExt5 (p.logNumRows - 2) (wit.rLu.extract 4 wit.rLu.size))
      (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.tauHi)
      (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.zHi)
      wit.wCur wit.wShift hwCur hwShift wit.zHi wit.hzHiSz rfl
      wit.luNum wit.luDen wit.hLeaves wit.trAir wit.hAirChk wit.hAirChals wit.hAirClm hNotAir
    have hBalRaw := whirVer_gkr_logup_extract_transparent wit.hm cfg.phaseTable W
      wit.alphaLu wit.betaBus wit.pubRat den0 wit.vNum wit.vDen
      (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)
      wit.rLu wit.hrLuSz wit.hpubRat hdenNe chain hRes0 hvN hvD hNotGkr hNotAlpha hNotBeta
    have hBF := hop4WhirVerSignedPubEntriesOpt_isBaseField cfg innerVk claim hop3Vk hop4aVk?
    have hBal : Cryptix.CertiFRI.Stark.Model.Balanced
        ((whirVerTraceBusItems cfg.phaseTable W ++
          negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)).map GlBusItem.toModel) := by
      rw [List.map_append, negSignedPubGlItems_toModel _ hBF]; exact hBalRaw
    let C : WhirVerAirBusCtx p.logNumRows cfg.phaseTable W
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) :=
      { hm_ge := wit.hm, hm_le := hmLe,
        hPubLen := hop4WhirVerSignedPubEntriesOpt_len_le cfg innerVk claim hop3Vk hop4aVk?,
        hPubBF := hBF,
        hPubTags := hop4WhirVerSignedPubEntriesOpt_tags cfg innerVk claim hop3Vk hop4aVk?,
        hRes := hRes0,
        hBal := hBal }
    have hPushOk := whirVer_dagPushOk_of_checkDagPushSafe C hCfgValid hPhWf cert hSafe dag hDagOut
    exact ⟨whirVerAirBusCtx_extract_trace C hCfgValid hPhWf dag hSsa hPushOk hCfgLen hCfgDig hNotDag⟩

/-- **End-to-End Transparent `Hop 4` / `Hop 4a` Verifier Acceptance → `DagSatisfied ∧ runWhirVerFsm = some true`:** -/
theorem verifyBoundHop4Transparent_implies_runWhirVerFsm
    {H : WhirHashOracle} {D : WhirQromX → Option WhirQromY} {p : WhirParams} {rc0 : WhirMCA.WhirRoundCert}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {env : ByteArray} (dag : Array DagEntry) (cert : DagPushCert)
    (hmLe : p.logNumRows ≤ 27) (hd : rc0.cert.d ≤ rc0.cert.thrLo)
    (hPhWf : phaseTableWellFormed cfg.phaseTable)
    (hSafe : checkDagPushSafe cfg.phaseTable cfg.memSize cert = true)
    (hSsa : DagEntriesSsa dag) (hDagOut : DagOutputsOutside dag 16 349)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hAccept : verifyBoundHop4TransparentForWhirVerWith H cfg p
      innerVk claim hop3Vk env hop4aVk? = true)
    (hOpen : ∀ (airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      unpackAirEnvelope env .transparent = some (airSection, whirBody) →
      verifyWhirVerAirSectionTransparentWith H cfg.phaseTable p
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) airSection = some outer →
      extractWhirRoot0 whirBody = some outer.root0 →
      Cryptix.CertiWHIR.verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody = true →
      ExistsValidWhirOpeningTransparent D p rc0 outer.zWhir outer.targets outer.root0) :
    (∃ (outer : OuterAirTransparentResult)
      (W : Fin (2 ^ (p.logNumRows - 2)) → MacroRow Goldilocks)
      (wit : AirSectionTransWitness H evalWhirVerBankedAirResidual
        (evalWhirVer16LogupLeaves cfg.phaseTable) p
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) outer)
      (den0 : GoldilocksExt5)
      (chain : GkrTransChain 0 (gkrLayerSchedule (p.logNumRows + 2)).toList
        #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
      BadWhirVerAirTransTranscript dag W wit den0 chain) ∨
    (∃ (tape : FsmTape) (steps : Nat),
      DagSatisfied dag tape.dagRegs ∧
      runWhirVerFsm cfg.phaseTable (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg.memSize (steps + 1) tape = some true) := by
  obtain ⟨outer, W, wit, den0, chain, hRes⟩ :=
    extract_whirVerAirTrace_of_verifyBoundHop4Transparent dag cert hmLe hd hPhWf hSafe hSsa hDagOut hCfgLen hCfgDig hAccept hOpen
  rcases hRes with hBad | hT
  · exact Or.inl ⟨outer, W, wit, den0, chain, hBad⟩
  · obtain ⟨T⟩ := hT
    exact Or.inr (chron_whirVerAir_sound T)

/-! ## 3. End-to-End Hiding ZK `Hop 4` / `Hop 4b` Extraction (`verifyBoundHop4ZkForWhirVerWith`) -/

private theorem validateHop4ZkLayout_unpack {p : WhirParams} {layout : Hop4ZkMaskLayout}
    (h : validateHop4ZkLayout p = some layout) :
    p.mode = .zk ∧ p.numCols = 20 ∧ 5 ≤ p.logNumRows ∧ layout = Hop4ZkMaskLayout.build p.logNumRows := by
  unfold validateHop4ZkLayout at h
  by_cases hg1 : p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid || p.numCols != 20 || p.logNumRows < 5
  · simp [hg1] at h
  simp only [hg1, Bool.false_eq_true, ↓reduceIte] at h
  simp at h
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff, not_lt] at hg1
  exact ⟨hg1.1.1.1.1, hg1.1.2, hg1.2, h.2.2.symm⟩

private theorem arrayToFinExt5_push_snoc {n : ℕ} (arr : Array GoldilocksExt5) (x : GoldilocksExt5)
    (hsz : arr.size = n) :
    Qrom.arrayToFinExt5 (n + 1) (arr.push x) = Fin.snoc (Qrom.arrayToFinExt5 n arr) x.toModel := by
  funext i
  unfold Qrom.arrayToFinExt5
  by_cases hi : i.val < n
  · have hcast : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc]
    simp only [Fin.val_castSucc]
    have hlt1 : i.val < (arr.push x).size := by simp [hsz]; omega
    have hlt2 : i.val < arr.size := by omega
    rw [getElem!_pos (arr.push x) i.val hlt1, getElem!_pos arr i.val hlt2, Array.getElem_push_lt hlt2]
  · have hlast : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    rw [hlast, Fin.snoc_last]
    simp only [Fin.val_last]
    have hlt1 : n < (arr.push x).size := by simp [hsz]
    rw [getElem!_pos (arr.push x) n hlt1]
    subst hsz; simp [Array.getElem_push_eq]

/-- Explicit quantified non-WHIR bad event for a hiding ZK `Hop 4` / `Hop 4b` `WhirVerAir`
transcript `(WExt, gMask, wit, y0, vDen0, chain)`: union of `BadShiftBatchZk` (including
`BadZkMaskEta`), `BadOuterAirZk`, `BadGkrZkChain`, `BadLogUpAlpha`, `BadLogUpBeta`, and
`BadWhirVerDagHash` (evaluated on the unblinded lower half `W := lowerHalfTrace WExt`). -/
def BadWhirVerAirZkTranscript {H : WhirHashOracle} {p : WhirParams}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {outer : OuterAirZkResult}
    (dag : Array DagEntry)
    (WExt : Fin (2 ^ (p.logNumRows - 1)) → MacroRow Goldilocks)
    (gMask : Nat → Fp5Model)
    (wit : AirSectionZkWitness H evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable)
      p (Hop4ZkMaskLayout.build p.logNumRows)
      (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
      (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) outer)
    (y0 vDen0 : GoldilocksExt5)
    (chain : GkrZkChain 0 0 (gkrLayerSchedule (p.logNumRows + 2)).toList wit.gkrRecords.toList
      #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen) : Prop :=
  let W := lowerHalfTrace (by have := wit.hm; omega) WExt
  BadShiftBatchZk wit.hm WExt gMask (Hop4ZkMaskLayout.build p.logNumRows)
    wit.pubRat wit.gkrRecords wit.rLu wit.yFinal wit.lamNum wit.lamDen wit.offsetAir
    (wit.zHi.push wit.zM) wit.maskEvalAir wit.offsetSh (outer.zWhir.push wit.zMSh) wit.maskEvalSh
    wit.eta (macroRowToModel wit.wCur) (shiftInToModel wit.wShift)
    (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.zHi) wit.zM.toModel
    wit.z0.toModel wit.z1.toModel wit.muA.toModel wit.muB.toModel wit.muC.toModel wit.muD.toModel
    wit.gammaSh.toModel wit.trSh ∨
  BadOuterAirZk whirVerAirResidualCount
    (whirVerAirEvalZkFn (by have := wit.hm; omega) WExt wit.zeta)
    (whirVerLeafNumZkFn (by have := wit.hm; omega) cfg.phaseTable WExt wit.alphaLu wit.betaBus (wit.rLu.extract 0 4))
    (whirVerLeafDenZkFn (by have := wit.hm; omega) cfg.phaseTable WExt wit.alphaLu wit.betaBus (wit.rLu.extract 0 4))
    (whirVerResRowsFn W)
    gMask (Hop4ZkMaskLayout.build p.logNumRows) wit.gkrRecords.size wit.pubRat wit.rLu wit.yFinal
    wit.vNum wit.vDen wit.lamNum wit.lamDen wit.offsetAir
    (Qrom.arrayToFinExt5 (p.logNumRows - 2) (wit.rLu.extract 4 wit.rLu.size))
    (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.tauHi) wit.zeta.toModel wit.trAir ∨
  BadGkrZkChain gMask (Hop4ZkMaskLayout.build p.logNumRows) wit.pubRat chain
    (castCube (by simp [(gkrLayerSchedule_valid (p.logNumRows + 2)).2])
      (flattenLeafTable (by have := wit.hm; omega) (whirVerLeafNumTable cfg.phaseTable wit.alphaLu wit.betaBus W)))
    (castCube (by simp [(gkrLayerSchedule_valid (p.logNumRows + 2)).2])
      (flattenLeafTable (by have := wit.hm; omega) (whirVerLeafDenTable cfg.phaseTable wit.alphaLu wit.betaBus W))) ∨
  BadLogUpAlpha
    ((whirVerTraceBusItems cfg.phaseTable W).map GlBusItem.toModel ++
      negSignedPubBusItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    wit.alphaLu.toModel ∨
  BadLogUpBeta
    ((whirVerTraceBusItems cfg.phaseTable W).map GlBusItem.toModel ++
      negSignedPubBusItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    wit.alphaLu.toModel wit.betaBus.toModel ∨
  BadWhirVerDagHash W dag

/-- **Master Hiding ZK `Hop 4` / `Hop 4b` Boundary 1 Extraction Theorem:**
Whenever `verifyBoundHop4ZkForWhirVerWith` accepts with `p.logNumRows ≤ 27`, a committed ZK
opening `ExistsValidWhirZkWithWeightOpening` (matching `outer.extraMask`), well-formed
`phaseTableWellFormed cfg.phaseTable`, certified static `OP_CH_DAG_PUSH` safety
`checkDagPushSafe cfg.phaseTable cfg.memSize cert = true`, and SSA DAG `DagEntriesSsa dag`
with `DagOutputsOutside dag 16 349`:
EITHER `BadWhirVerAirZkTranscript` occurs on `(WExt, gMask)`,
OR the unblinded lower half **`W := lowerHalfTrace WExt` directly constructs a concrete
`ChronWhirVerAirTrace (hop4PubIoMapOpt ...) cfg dag`**! -/
theorem extract_whirVerAirTrace_of_verifyBoundHop4Zk
    {H : WhirHashOracle} {D : WhirQromX → Option WhirQromY} {p : WhirParams} {rc0 : WhirMCA.WhirRoundCert}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {env : ByteArray} (dag : Array DagEntry) (cert : DagPushCert)
    (hmLe : p.logNumRows ≤ 27) (hd : rc0.cert.d ≤ rc0.cert.thrLo)
    (hPhWf : phaseTableWellFormed cfg.phaseTable)
    (hSafe : checkDagPushSafe cfg.phaseTable cfg.memSize cert = true)
    (hSsa : DagEntriesSsa dag) (hDagOut : DagOutputsOutside dag 16 349)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hAccept : verifyBoundHop4ZkForWhirVerWith H cfg p
      innerVk claim hop3Vk env hop4aVk? = true)
    (hOpen : ∀ (layout : Hop4ZkMaskLayout) (airSection whirBody : ByteArray)
      (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
      validateHop4ZkLayout p = some layout →
      unpackAirEnvelope env .zk = some (airSection, whirBody) →
      verifyWhirVerAirSectionZkWith H cfg.phaseTable p layout
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) airSection = some outer →
      verifyWhirZkWithWeightWith H p outer.zWhir outer.targetsExt (some outer.extraMask) whirBody =
        some (outer.root0, maskT) →
      ExistsValidWhirZkWithWeightOpening D p rc0 outer.zWhir outer.targetsExt outer.extraMask outer.root0) :
    ∃ (outer : OuterAirZkResult)
      (WExt : Fin (2 ^ (p.logNumRows - 1)) → MacroRow Goldilocks)
      (gMask : Nat → Fp5Model)
      (wit : AirSectionZkWitness H evalWhirVerBankedAirResidual
        (evalWhirVer16LogupLeaves cfg.phaseTable) p (Hop4ZkMaskLayout.build p.logNumRows)
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) outer)
      (y0 vDen0 : GoldilocksExt5)
      (chain : GkrZkChain 0 0 (gkrLayerSchedule (p.logNumRows + 2)).toList wit.gkrRecords.toList
        #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
      BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain ∨
      Nonempty (ChronWhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg dag) := by
  obtain ⟨hCfgValid, layout, airSection, whirBody, outer, maskT, hLay, hUnp, hAir, hWhir⟩ :=
    verifyBoundHop4ZkForWhirVerWith_binds_root0_and_whir H cfg p
      innerVk claim hop3Vk env hop4aVk? hAccept
  obtain ⟨_, _, hm5, hLayEq⟩ := validateHop4ZkLayout_unpack hLay
  subst hLayEq
  obtain ⟨wit⟩ := verifyAirSectionZkWithSpec_unpack _ _ _ _ _ _ _ _ _ hAir
  obtain ⟨y0, vDen0, _, hy0Ne1, _, hrecSz, hrecSpec, ⟨chain⟩⟩ :=
    verifyGkrLogupZkWith_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ wit.hgkr
  have hOp := hOpen (Hop4ZkMaskLayout.build p.logNumRows) airSection whirBody outer maskT hLay hUnp hAir hWhir
  obtain ⟨WExt0, gMask, hWtargets0, hgMaskEval⟩ := extract_baseField_trace_zk (by omega) hd hOp
  have hDim : (p.logNumRows + 1) - 2 = p.logNumRows - 1 := by omega
  let WExt : Fin (2 ^ (p.logNumRows - 1)) → MacroRow Goldilocks :=
    fun idx => WExt0 ⟨idx.val, by rw [hDim]; exact idx.isLt⟩
  have hWtargets : ∀ c : Fin 20,
      Multilinear.mleEval (colTableOfTrace (m := p.logNumRows + 1) (by omega) WExt c)
        (Fin.snoc (Qrom.arrayToFinExt5 p.logNumRows outer.zWhir) wit.zMSh.toModel) =
      (Qrom.arrayToFinExt5 20 outer.targetsExt) c := fun c => by
    have h0 := hWtargets0 c
    rw [wit.hMsbCoord, arrayToFinExt5_push_snoc outer.zWhir wit.zMSh wit.hzWhirSz] at h0
    have htab : colTableOfTrace (m := p.logNumRows + 1) (by omega) WExt c =
        colTableOfTrace (m := p.logNumRows + 1) (by omega) WExt0 c := by
      funext bits; unfold colTableOfTrace; dsimp only [WExt]
    rw [htab]; exact h0
  refine ⟨outer, WExt, gMask, wit, y0, vDen0, chain, ?_⟩
  by_cases hBad : BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain
  · exact Or.inl hBad
  · right
    let W := lowerHalfTrace (by omega : 2 ≤ p.logNumRows) WExt
    have hNotSh : ¬ BadShiftBatchZk wit.hm WExt gMask (Hop4ZkMaskLayout.build p.logNumRows)
        wit.pubRat wit.gkrRecords wit.rLu wit.yFinal wit.lamNum wit.lamDen wit.offsetAir
        (wit.zHi.push wit.zM) wit.maskEvalAir wit.offsetSh (outer.zWhir.push wit.zMSh) wit.maskEvalSh
        wit.eta (macroRowToModel wit.wCur) (shiftInToModel wit.wShift)
        (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.zHi) wit.zM.toModel
        wit.z0.toModel wit.z1.toModel wit.muA.toModel wit.muB.toModel wit.muC.toModel wit.muD.toModel
        wit.gammaSh.toModel wit.trSh := fun h => hBad (Or.inl h)
    have hNotAir : ¬ BadOuterAirZk whirVerAirResidualCount
        (whirVerAirEvalZkFn (by omega) WExt wit.zeta)
        (whirVerLeafNumZkFn (by omega) cfg.phaseTable WExt wit.alphaLu wit.betaBus (wit.rLu.extract 0 4))
        (whirVerLeafDenZkFn (by omega) cfg.phaseTable WExt wit.alphaLu wit.betaBus (wit.rLu.extract 0 4))
        (whirVerResRowsFn W)
        gMask (Hop4ZkMaskLayout.build p.logNumRows) wit.gkrRecords.size wit.pubRat wit.rLu wit.yFinal
        wit.vNum wit.vDen wit.lamNum wit.lamDen wit.offsetAir
        (Qrom.arrayToFinExt5 (p.logNumRows - 2) (wit.rLu.extract 4 wit.rLu.size))
        (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.tauHi) wit.zeta.toModel wit.trAir :=
      fun h => hBad (Or.inr (Or.inl h))
    have hNotGkr : ¬ BadGkrZkChain gMask (Hop4ZkMaskLayout.build p.logNumRows) wit.pubRat chain
        (castCube (by simp [(gkrLayerSchedule_valid (p.logNumRows + 2)).2])
          (flattenLeafTable (by omega) (whirVerLeafNumTable cfg.phaseTable wit.alphaLu wit.betaBus W)))
        (castCube (by simp [(gkrLayerSchedule_valid (p.logNumRows + 2)).2])
          (flattenLeafTable (by omega) (whirVerLeafDenTable cfg.phaseTable wit.alphaLu wit.betaBus W))) :=
      fun h => hBad (Or.inr (Or.inr (Or.inl h)))
    have hNotAlpha : ¬ BadLogUpAlpha
        ((whirVerTraceBusItems cfg.phaseTable W).map GlBusItem.toModel ++
          negSignedPubBusItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
        wit.alphaLu.toModel := fun h => hBad (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hNotBeta : ¬ BadLogUpBeta
        ((whirVerTraceBusItems cfg.phaseTable W).map GlBusItem.toModel ++
          negSignedPubBusItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
        wit.alphaLu.toModel wit.betaBus.toModel := fun h => hBad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hNotDag : ¬ BadWhirVerDagHash W dag :=
      fun h => hBad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    -- Unconditional `Hop4ZkBatchSlotBounds` for `Hop4ZkMaskLayout.build p.logNumRows`!
    have hLayLayers : (Hop4ZkMaskLayout.build p.logNumRows).layers = gkrLayerSchedule (p.logNumRows + 2) := rfl
    have hLayM : (Hop4ZkMaskLayout.build p.logNumRows).m = p.logNumRows := rfl
    have hzAirSz : (wit.zHi.push wit.zM).size = p.logNumRows - 1 := by simp [wit.hzHiSz]; omega
    have hzShSz : (outer.zWhir.push wit.zMSh).size = p.logNumRows + 1 := by simp [wit.hzWhirSz]
    have hBounds := hop4ZkMaskLayout_build_slotBounds wit.hm (hLayLayers.symm ▸ hrecSz)
      (fun k hk => hLayLayers.symm ▸ hrecSpec k hk) hzAirSz hzShSz
    have hMaskBatch :
        let res := buildHop4ZkMaskBatch (Hop4ZkMaskLayout.build p.logNumRows) wit.pubRat wit.gkrRecords
          wit.rLu wit.yFinal wit.lamNum wit.lamDen wit.offsetAir
          (wit.zHi.push wit.zM) wit.maskEvalAir wit.offsetSh (outer.zWhir.push wit.zMSh) wit.maskEvalSh wit.eta
        maskInner res.1 gMask = GoldilocksExt5.toModel res.2 := by
      dsimp only; rw [← wit.hMaskBatch.1, ← wit.hMaskBatch.2]; exact hgMaskEval
    -- Stage 1B (ZK): Extract ALL `2 * records.size + 4` ZOOK mask discrepancies = 0 + `(wCur, wShift)`!
    obtain ⟨hdiscs0, hwCur, hwShift⟩ := shiftBatch_extract_zk wit.hm hLayM hzShSz
      (arrayToFinExt5_push_snoc outer.zWhir wit.zMSh wit.hzWhirSz)
      hBounds hMaskBatch hWtargets wit.hShChk wit.hShChals wit.hShClm hNotSh
    -- Stage 1C (ZK): Extract exact base-field residuals = 0 on `W = lowerHalfTrace WExt` + GKR boundaries!
    have hrSlotSz : (wit.rLu.extract 0 4).size = 4 := by simp [Array.size_extract, wit.hrLuSz]; omega
    obtain ⟨hRes0, hvN, hvD⟩ := whirVer_outer_air_extract_zk wit.hm cfg.phaseTable WExt gMask
      (Hop4ZkMaskLayout.build p.logNumRows) wit.gkrRecords wit.pubRat wit.alphaLu wit.betaBus
      wit.yFinal wit.vNum wit.vDen wit.zeta wit.lamNum wit.lamDen wit.offsetAir
      wit.rLu (wit.zHi.push wit.zM) wit.maskEvalAir wit.offsetSh (outer.zWhir.push wit.zMSh) wit.maskEvalSh
      (wit.rLu.extract 0 4) hrSlotSz
      (Qrom.arrayToFinExt5 (p.logNumRows - 2) (wit.rLu.extract 4 wit.rLu.size))
      (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.tauHi)
      (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.zHi) wit.zM.toModel
      wit.wCur wit.wShift hLayM hwCur hwShift wit.zHi wit.hzHiSz rfl
      (by simp [wit.hzHiSz]) (arrayToFinExt5_push_snoc wit.zHi wit.zM wit.hzHiSz)
      hdiscs0 wit.luNum wit.luDen wit.hLeaves wit.trAir wit.hAirChk wit.hAirChals wit.hAirClm hNotAir
    -- Stage 1D/1E (ZK): Extract `Model.Balanced` on `W`!
    have hBalRaw := whirVer_gkr_logup_extract_zk wit.hm cfg.phaseTable W gMask
      wit.alphaLu wit.betaBus wit.pubRat y0 vDen0 wit.yFinal wit.vNum wit.vDen
      wit.lamNum wit.lamDen wit.offsetAir
      (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)
      wit.rLu (wit.zHi.push wit.zM) wit.maskEvalAir wit.offsetSh (outer.zWhir.push wit.zMSh) wit.maskEvalSh
      wit.gkrRecords wit.hrLuSz wit.hpubRat hy0Ne1 hrecSz hrecSpec hdiscs0 chain
      hRes0 hvN hvD hNotGkr hNotAlpha hNotBeta
    have hBF := hop4WhirVerSignedPubEntriesOpt_isBaseField cfg innerVk claim hop3Vk hop4aVk?
    have hBal : Cryptix.CertiFRI.Stark.Model.Balanced
        ((whirVerTraceBusItems cfg.phaseTable W ++
          negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)).map GlBusItem.toModel) := by
      rw [List.map_append, negSignedPubGlItems_toModel _ hBF]; exact hBalRaw
    let C : WhirVerAirBusCtx p.logNumRows cfg.phaseTable W
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) :=
      { hm_ge := wit.hm, hm_le := hmLe,
        hPubLen := hop4WhirVerSignedPubEntriesOpt_len_le cfg innerVk claim hop3Vk hop4aVk?,
        hPubBF := hBF,
        hPubTags := hop4WhirVerSignedPubEntriesOpt_tags cfg innerVk claim hop3Vk hop4aVk?,
        hRes := hRes0,
        hBal := hBal }
    have hPushOk := whirVer_dagPushOk_of_checkDagPushSafe C hCfgValid hPhWf cert hSafe dag hDagOut
    exact ⟨whirVerAirBusCtx_extract_trace C hCfgValid hPhWf dag hSsa hPushOk hCfgLen hCfgDig hNotDag⟩

/-- **End-to-End Hiding ZK `Hop 4` / `Hop 4b` Verifier Acceptance → `DagSatisfied ∧ runWhirVerFsm = some true`:** -/
theorem verifyBoundHop4Zk_implies_runWhirVerFsm
    {H : WhirHashOracle} {D : WhirQromX → Option WhirQromY} {p : WhirParams} {rc0 : WhirMCA.WhirRoundCert}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {env : ByteArray} (dag : Array DagEntry) (cert : DagPushCert)
    (hmLe : p.logNumRows ≤ 27) (hd : rc0.cert.d ≤ rc0.cert.thrLo)
    (hPhWf : phaseTableWellFormed cfg.phaseTable)
    (hSafe : checkDagPushSafe cfg.phaseTable cfg.memSize cert = true)
    (hSsa : DagEntriesSsa dag) (hDagOut : DagOutputsOutside dag 16 349)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hAccept : verifyBoundHop4ZkForWhirVerWith H cfg p
      innerVk claim hop3Vk env hop4aVk? = true)
    (hOpen : ∀ (layout : Hop4ZkMaskLayout) (airSection whirBody : ByteArray)
      (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
      validateHop4ZkLayout p = some layout →
      unpackAirEnvelope env .zk = some (airSection, whirBody) →
      verifyWhirVerAirSectionZkWith H cfg.phaseTable p layout
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) airSection = some outer →
      verifyWhirZkWithWeightWith H p outer.zWhir outer.targetsExt (some outer.extraMask) whirBody =
        some (outer.root0, maskT) →
      ExistsValidWhirZkWithWeightOpening D p rc0 outer.zWhir outer.targetsExt outer.extraMask outer.root0) :
    (∃ (outer : OuterAirZkResult)
      (WExt : Fin (2 ^ (p.logNumRows - 1)) → MacroRow Goldilocks)
      (gMask : Nat → Fp5Model)
      (wit : AirSectionZkWitness H evalWhirVerBankedAirResidual
        (evalWhirVer16LogupLeaves cfg.phaseTable) p (Hop4ZkMaskLayout.build p.logNumRows)
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) outer)
      (y0 vDen0 : GoldilocksExt5)
      (chain : GkrZkChain 0 0 (gkrLayerSchedule (p.logNumRows + 2)).toList wit.gkrRecords.toList
        #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
      BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain) ∨
    (∃ (tape : FsmTape) (steps : Nat),
      DagSatisfied dag tape.dagRegs ∧
      runWhirVerFsm cfg.phaseTable (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg.memSize (steps + 1) tape = some true) := by
  obtain ⟨outer, WExt, gMask, wit, y0, vDen0, chain, hRes⟩ :=
    extract_whirVerAirTrace_of_verifyBoundHop4Zk dag cert hmLe hd hPhWf hSafe hSsa hDagOut hCfgLen hCfgDig hAccept hOpen
  rcases hRes with hBad | hT
  · exact Or.inl ⟨outer, WExt, gMask, wit, y0, vDen0, chain, hBad⟩
  · obtain ⟨T⟩ := hT
    exact Or.inr (chron_whirVerAir_sound T)

/-! ## 4. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.whirVer_dagPushOk_of_checkDagPushSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whirVer_dagPushOk_of_checkDagPushSafe

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.whirVerAirBusCtx_extract_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whirVerAirBusCtx_extract_trace

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.extract_whirVerAirTrace_of_verifyBoundHop4Transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extract_whirVerAirTrace_of_verifyBoundHop4Transparent

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.verifyBoundHop4Transparent_implies_runWhirVerFsm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyBoundHop4Transparent_implies_runWhirVerFsm

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.extract_whirVerAirTrace_of_verifyBoundHop4Zk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extract_whirVerAirTrace_of_verifyBoundHop4Zk

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.verifyBoundHop4Zk_implies_runWhirVerFsm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyBoundHop4Zk_implies_runWhirVerFsm

end Cryptix.CertiWHIR.Exec.TraceExtract
