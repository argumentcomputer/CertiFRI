import CryptixProofs.CertiWHIR.Exec.TraceExtract.OuterAirExtract

/-!
# Boundary 1, Stage 1E-1: Exact `4`-Ary & Top-Binary LogUp-GKR Soundness Extraction (Transparent & ZK)

Zero-`sorry` interactive/Fiat-Shamir soundness extraction for `verifyGkrLogupTransparentWith`
(`Hop4Air.lean:543`) and `verifyGkrLogupZkWith` (`Hop4Air.lean:680`), covering BOTH even and odd
`lGkr = m + 2` (`m ≥ 5`):

1. **Schedule & Bottom-Up Rational Tree (`GkrSpecsValid`, `gkrRootOfList`):**
   - `gkrLayerSchedule_valid`: exact structural validity of `gkrLayerSchedule lGkr` (`arity = 1, deg = 3`
     top binary layer if `lGkr` odd, followed by `lGkr / 2` `4`-ary `arity = 2, deg = 5` layers).
   - `gkrRootOfList_ratSum`: bottom-up rational-addition invariant — whenever every leaf denominator
     is nonzero, the root denominator is nonzero and `rootN ![] / rootD ![] = ∑ b, leafN b / leafD b`.
   - `flattenLeafTable_mleEval` & `flattenLeafTable_sum`: connects `OuterAirExtract`'s nested
     `(rSlot, rHiLu)` MLE directly to the `(m + 2)`-bit GKR leaf hypercube.
2. **Single-Layer Transparent Extraction (`gkrLayer2_extract_trans`, `gkrLayer4_extract_trans`):**
   - Exact `HasCoordDeg 3` / `HasCoordDeg 5`, `RbrSound` (`3/p^5` or `5/p^5` per round),
     `FractionLE` bounds for `BadGkrLam` (`1/p^5`), `BadGkrFold2` (`2/p^5`), `BadGkrFold4` (`4/p^5`).
3. **Single-Layer ZK Extraction (`gkrLayer2_extract_zk`, `gkrLayer4_extract_zk`):**
   - Exact `HasCoordDeg 3` / `HasCoordDeg 5` over `(u, y) ∈ F^{d + 1}` with ZOOK mask `G_k`
     and child randomizers `g(off_k + j)` (`hdiscs0` cancels `zookMaskHypercubeSum` and binds `gEval_k`),
     exact `RbrSound` & `FractionLE` bounds, and `(1 - y0)` cancellation at the root!
4. **Executable Verifier Unpacking & Full Multi-Layer Induction:**
   - `verifyGkrLogupTransparentWith_extract` → `rootN ![] = pubRat.toModel * rootD ![] ∧ rootD ![] ≠ 0`.
   - `verifyGkrLogupZkWith_unpack_records` → exact `records.size = layers.size` & `spec`/`uL.size`
     bounds feeding `hop4ZkMaskLayout_build_slotBounds` unconditionally!
   - `verifyGkrLogupZkWith_extract` → `rootN ![] = pubRat.toModel * rootD ![]`.
5. **Unified `computeSignedPubRat` + Schwartz-Zippel Bus Balance (`gkr_root_implies_balanced`):**
   - Works identically for BOTH Transparent and ZK (ZERO `den0 ≠ 0` gap in ZK!):
     from `rootN ![] = pubRat.toModel * rootD ![]`, `computeSignedPubRat = some pubRat`,
     `¬ BadLogUpAlpha`, and `¬ BadLogUpBeta`, proves `Model.Balanced (traceItems ++ negSignedPubBusItems signedPubEntries)`!
-/

set_option autoImplicit false

noncomputable section

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Sumcheck
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. GKR Layer Schedule Validity, Bottom-Up Rational Tree & Hypercube Folding -/

/-- Exact structural validity of a GKR layer-spec suffix starting at parent bit-depth `d`. -/
def GkrSpecsValid : ℕ → List GkrLayerSpec → Prop
  | _, [] => True
  | d, spec :: rest =>
    spec.bitDepth = d ∧
    ((spec.arity = 1 ∧ spec.deg = 3) ∨ (spec.arity = 2 ∧ spec.deg = 5)) ∧
    GkrSpecsValid (d + spec.arity) rest

/-- Total arity sum of a list of GKR layer specs. -/
def gkrSpecsAritySum (ls : List GkrLayerSpec) : ℕ :=
  (ls.map (·.arity)).sum

private theorem gkrLayerSchedule4Ary_toList (k l : ℕ) (acc : Array GkrLayerSpec) :
    (gkrLayerSchedule4Ary k l acc).toList =
      acc.toList ++ (List.range k).map fun i => { bitDepth := l + 2 * i, arity := 2, deg := 5 } := by
  induction k generalizing l acc with
  | zero => simp [gkrLayerSchedule4Ary]
  | succ k ih =>
    rw [gkrLayerSchedule4Ary, ih]
    simp only [Array.toList_push, List.append_assoc, List.singleton_append]
    congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, Nat.add_zero]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    congr 1; omega

private theorem gkrSpecsValid_4ary_range (k l : ℕ) :
    GkrSpecsValid l ((List.range k).map fun i => { bitDepth := l + 2 * i, arity := 2, deg := 5 }) ∧
    gkrSpecsAritySum ((List.range k).map fun i => { bitDepth := l + 2 * i, arity := 2, deg := 5 }) = 2 * k := by
  induction k generalizing l with
  | zero => exact ⟨trivial, by simp [gkrSpecsAritySum]⟩
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hmap : (List.map ((fun i => ({ bitDepth := l + 2 * i, arity := 2, deg := 5 } : GkrLayerSpec)) ∘ Nat.succ)
        (List.range k)) =
      (List.range k).map fun i => { bitDepth := (l + 2) + 2 * i, arity := 2, deg := 5 } := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]; congr 1; omega
    rw [hmap]
    obtain ⟨hv, hs⟩ := ih (l + 2)
    refine ⟨⟨by simp, Or.inr ⟨rfl, rfl⟩, hv⟩, ?_⟩
    unfold gkrSpecsAritySum at hs ⊢
    simp only [List.map_cons, List.sum_cons, hs]
    omega

/-- `gkrLayerSchedule lGkr` satisfies `GkrSpecsValid 0` and sums to exact leaf bit-depth `lGkr`. -/
theorem gkrLayerSchedule_valid (lGkr : ℕ) :
    GkrSpecsValid 0 (gkrLayerSchedule lGkr).toList ∧
    gkrSpecsAritySum (gkrLayerSchedule lGkr).toList = lGkr := by
  unfold gkrLayerSchedule
  by_cases hodd : lGkr % 2 = 1
  · simp only [hodd, beq_self_eq_true, ↓reduceIte]
    rw [gkrLayerSchedule4Ary_toList]
    simp only [List.singleton_append]
    obtain ⟨hv, hs⟩ := gkrSpecsValid_4ary_range (lGkr / 2) 1
    refine ⟨⟨rfl, Or.inl ⟨rfl, rfl⟩, hv⟩, ?_⟩
    unfold gkrSpecsAritySum at hs ⊢
    simp only [List.map_cons, List.sum_cons, hs]
    omega
  · have hmod0 : lGkr % 2 = 0 := by omega
    have hbeq : (lGkr % 2 == 1) = false := by simp [hmod0]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [gkrLayerSchedule4Ary_toList]
    simp only [List.nil_append]
    obtain ⟨hv, hs⟩ := gkrSpecsValid_4ary_range (lGkr / 2) 0
    exact ⟨hv, by omega⟩

/-- Prepend two bits `(b0, b1)` (LSB-first: index 0 is `b0`, index 1 is `b1`) onto `u : Fin d → α`. -/
@[inline] def cons2 {α : Type*} {d : ℕ} (b0 b1 : α) (u : Fin d → α) : Fin (d + 2) → α :=
  Fin.cons b0 (Fin.cons b1 u)

/-- Binary GKR rational-addition step (`arity = 1`, `d + 1 → d`). -/
def gkrStep2Num {d : ℕ} (cN cD : (Fin (d + 1) → Bool) → Fp5Model) (u : Fin d → Bool) : Fp5Model :=
  cN (Fin.cons false u) * cD (Fin.cons true u) + cN (Fin.cons true u) * cD (Fin.cons false u)

/-- Binary GKR denominator-product step (`arity = 1`, `d + 1 → d`). -/
def gkrStep2Den {d : ℕ} (cD : (Fin (d + 1) → Bool) → Fp5Model) (u : Fin d → Bool) : Fp5Model :=
  cD (Fin.cons false u) * cD (Fin.cons true u)

/-- `4`-ary GKR rational-addition step (`arity = 2`, `d + 2 → d`). -/
def gkrStep4Num {d : ℕ} (cN cD : (Fin (d + 2) → Bool) → Fp5Model) (u : Fin d → Bool) : Fp5Model :=
  let n0 := cN (cons2 false false u); let n1 := cN (cons2 true false u)
  let n2 := cN (cons2 false true u);  let n3 := cN (cons2 true true u)
  let d0 := cD (cons2 false false u); let d1 := cD (cons2 true false u)
  let d2 := cD (cons2 false true u);  let d3 := cD (cons2 true true u)
  (n0 * d1 + n1 * d0) * (d2 * d3) + (n2 * d3 + n3 * d2) * (d0 * d1)

/-- `4`-ary GKR denominator-product step (`arity = 2`, `d + 2 → d`). -/
def gkrStep4Den {d : ℕ} (cD : (Fin (d + 2) → Bool) → Fp5Model) (u : Fin d → Bool) : Fp5Model :=
  (cD (cons2 false false u) * cD (cons2 true false u)) *
  (cD (cons2 false true u) * cD (cons2 true true u))

theorem gkrStep2_ratSum {d : ℕ} (cN cD : (Fin (d + 1) → Bool) → Fp5Model)
    (hne : ∀ b : Fin (d + 1) → Bool, cD b ≠ 0) :
    (∀ u : Fin d → Bool, gkrStep2Den cD u ≠ 0) ∧
    (∑ u : Fin d → Bool, gkrStep2Num cN cD u / gkrStep2Den cD u) =
      ∑ b : Fin (d + 1) → Bool, cN b / cD b := by
  refine ⟨fun u => mul_ne_zero (hne _) (hne _), ?_⟩
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Bool)), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_bool]
  have hd0 : cD (Fin.cons false u) ≠ 0 := hne _
  have hd1 : cD (Fin.cons true u) ≠ 0 := hne _
  simp only [gkrStep2Num, gkrStep2Den, Fin.consEquiv_apply]
  field_simp [hd0, hd1]
  ring

theorem gkrStep4_ratSum {d : ℕ} (cN cD : (Fin (d + 2) → Bool) → Fp5Model)
    (hne : ∀ b : Fin (d + 2) → Bool, cD b ≠ 0) :
    (∀ u : Fin d → Bool, gkrStep4Den cD u ≠ 0) ∧
    (∑ u : Fin d → Bool, gkrStep4Num cN cD u / gkrStep4Den cD u) =
      ∑ b : Fin (d + 2) → Bool, cN b / cD b := by
  refine ⟨fun u => mul_ne_zero (mul_ne_zero (hne _) (hne _)) (mul_ne_zero (hne _) (hne _)), ?_⟩
  let e1 := Fin.consEquiv (fun _ : Fin (d + 2) => Bool)
  let e2 := Fin.consEquiv (fun _ : Fin (d + 1) => Bool)
  rw [← Equiv.sum_comp e1, Fintype.sum_prod_type_right]
  have hinner : ∀ b0 : Bool, ∀ v : Fin (d + 1) → Bool,
      cN (e1 (b0, v)) / cD (e1 (b0, v)) = cN (Fin.cons b0 v) / cD (Fin.cons b0 v) := fun _ _ => rfl
  simp_rw [hinner]
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hd0 : cD (Fin.cons false (Fin.cons false u)) ≠ 0 := hne _
  have hd1 : cD (Fin.cons true (Fin.cons false u)) ≠ 0 := hne _
  have hd2 : cD (Fin.cons false (Fin.cons true u)) ≠ 0 := hne _
  have hd3 : cD (Fin.cons true (Fin.cons true u)) ≠ 0 := hne _
  simp only [gkrStep4Num, gkrStep4Den, cons2, e2, Fin.consEquiv_apply]
  field_simp [hd0, hd1, hd2, hd3]
  ring

/-- Reindex a Boolean-hypercube table along an equality `h : n₁ = n₂`. -/
@[inline] def castCube {n₁ n₂ : ℕ} (h : n₁ = n₂) (f : (Fin n₂ → Bool) → Fp5Model) :
    (Fin n₁ → Bool) → Fp5Model :=
  fun b => f (fun i => b (i.cast h.symm))

theorem castCube_sum {n₁ n₂ : ℕ} (h : n₁ = n₂) (f : (Fin n₂ → Bool) → Fp5Model) :
    (∑ b : Fin n₁ → Bool, castCube h f b) = ∑ b : Fin n₂ → Bool, f b := by
  subst h; rfl

theorem castCube_div_sum {n₁ n₂ : ℕ} (h : n₁ = n₂) (f g : (Fin n₂ → Bool) → Fp5Model) :
    (∑ b : Fin n₁ → Bool, castCube h f b / castCube h g b) = ∑ b : Fin n₂ → Bool, f b / g b := by
  subst h; rfl

theorem castCube_mleEval {n₁ n₂ : ℕ} (h : n₁ = n₂) (f : (Fin n₂ → Bool) → Fp5Model)
    (r : Fin n₁ → Fp5Model) :
    Multilinear.mleEval (castCube h f) r = Multilinear.mleEval f (fun i => r (i.cast h.symm)) := by
  subst h; rfl

/-- Bottom-up rational-addition tree fold along a GKR layer-spec suffix `ls` from leaf tables
`(leafN, leafD)` of depth `d + gkrSpecsAritySum ls` to depth `d`. -/
def gkrFoldList : (d : ℕ) → (ls : List GkrLayerSpec) →
    ((Fin (d + gkrSpecsAritySum ls) → Bool) → Fp5Model) →
    ((Fin (d + gkrSpecsAritySum ls) → Bool) → Fp5Model) →
    ((Fin d → Bool) → Fp5Model) × ((Fin d → Bool) → Fp5Model)
  | d, [], leafN, leafD => (castCube (by simp [gkrSpecsAritySum]) leafN,
                            castCube (by simp [gkrSpecsAritySum]) leafD)
  | d, spec :: rest, leafN, leafD =>
    have hEq : (d + spec.arity) + gkrSpecsAritySum rest = d + gkrSpecsAritySum (spec :: rest) := by
      simp [gkrSpecsAritySum]; omega
    let (cN, cD) := gkrFoldList (d + spec.arity) rest (castCube hEq leafN) (castCube hEq leafD)
    if h1 : spec.arity = 1 then
      let cN1 : (Fin (d + 1) → Bool) → Fp5Model := castCube (by omega) cN
      let cD1 : (Fin (d + 1) → Bool) → Fp5Model := castCube (by omega) cD
      (gkrStep2Num cN1 cD1, gkrStep2Den cD1)
    else if h2 : spec.arity = 2 then
      let cN2 : (Fin (d + 2) → Bool) → Fp5Model := castCube (by omega) cN
      let cD2 : (Fin (d + 2) → Bool) → Fp5Model := castCube (by omega) cD
      (gkrStep4Num cN2 cD2, gkrStep4Den cD2)
    else
      (fun _ => 0, fun _ => 1)

/-- Bottom-up rational-addition invariant along ANY valid GKR schedule suffix `ls`. -/
theorem gkrFoldList_ratSum (d : ℕ) (ls : List GkrLayerSpec) (hval : GkrSpecsValid d ls)
    (leafN leafD : (Fin (d + gkrSpecsAritySum ls) → Bool) → Fp5Model)
    (hne : ∀ b, leafD b ≠ 0) :
    (∀ u : Fin d → Bool, (gkrFoldList d ls leafN leafD).2 u ≠ 0) ∧
    (∑ u : Fin d → Bool, (gkrFoldList d ls leafN leafD).1 u / (gkrFoldList d ls leafN leafD).2 u) =
      ∑ b : Fin (d + gkrSpecsAritySum ls) → Bool, leafN b / leafD b := by
  induction ls generalizing d with
  | nil =>
    refine ⟨fun u => hne _, ?_⟩
    simp only [gkrFoldList]
    exact castCube_sum (by simp [gkrSpecsAritySum]) (fun b => leafN b / leafD b)
  | cons spec rest ih =>
    rcases hval with ⟨_, hspec, hrest⟩
    have hEq : (d + spec.arity) + gkrSpecsAritySum rest = d + gkrSpecsAritySum (spec :: rest) := by
      simp [gkrSpecsAritySum]; omega
    obtain ⟨hcNe, hcSum⟩ := ih (d + spec.arity) hrest (castCube hEq leafN) (castCube hEq leafD)
      (fun b => hne _)
    have hleafSum : (∑ b, castCube hEq leafN b / castCube hEq leafD b) =
        ∑ b, leafN b / leafD b :=
      castCube_div_sum hEq leafN leafD
    rcases hspec with ⟨ha1, _⟩ | ⟨ha2, _⟩
    · simp only [gkrFoldList, ha1, ↓reduceDIte]
      obtain ⟨h2Ne, h2Sum⟩ := gkrStep2_ratSum
        (castCube (by omega : d + 1 = d + spec.arity) (gkrFoldList (d + spec.arity) rest (castCube hEq leafN) (castCube hEq leafD)).1)
        (castCube (by omega : d + 1 = d + spec.arity) (gkrFoldList (d + spec.arity) rest (castCube hEq leafN) (castCube hEq leafD)).2)
        (fun b => hcNe _)
      refine ⟨h2Ne, ?_⟩
      rw [h2Sum, castCube_div_sum (by omega : d + 1 = d + spec.arity), hcSum, hleafSum]
    · have h21 : ¬ (2 = 1) := by decide
      simp only [gkrFoldList, ha2, h21, ↓reduceDIte]
      obtain ⟨h4Ne, h4Sum⟩ := gkrStep4_ratSum
        (castCube (by omega : d + 2 = d + spec.arity) (gkrFoldList (d + spec.arity) rest (castCube hEq leafN) (castCube hEq leafD)).1)
        (castCube (by omega : d + 2 = d + spec.arity) (gkrFoldList (d + spec.arity) rest (castCube hEq leafN) (castCube hEq leafD)).2)
        (fun b => hcNe _)
      refine ⟨h4Ne, ?_⟩
      rw [h4Sum, castCube_div_sum (by omega : d + 2 = d + spec.arity), hcSum, hleafSum]

/-- Root `(rootN, rootD) ∈ Fp5Model × Fp5Model` of the canonical GKR tree for `lGkr` leaf bits. -/
def gkrTreeRoot {lGkr : ℕ} (leafN leafD : (Fin lGkr → Bool) → Fp5Model) : Fp5Model × Fp5Model :=
  have hsum : 0 + gkrSpecsAritySum (gkrLayerSchedule lGkr).toList = lGkr := by
    rw [Nat.zero_add, (gkrLayerSchedule_valid lGkr).2]
  let res := gkrFoldList 0 (gkrLayerSchedule lGkr).toList (castCube hsum leafN) (castCube hsum leafD)
  (res.1 Fin.elim0, res.2 Fin.elim0)

/-- Root rational-addition identity for `gkrTreeRoot`: if every leaf denominator is nonzero,
`rootD ≠ 0` and `rootN / rootD = ∑ b : Fin lGkr → Bool, leafN b / leafD b`. -/
theorem gkrTreeRoot_ratSum {lGkr : ℕ} (leafN leafD : (Fin lGkr → Bool) → Fp5Model)
    (hne : ∀ b : Fin lGkr → Bool, leafD b ≠ 0) :
    (gkrTreeRoot leafN leafD).2 ≠ 0 ∧
    (gkrTreeRoot leafN leafD).1 / (gkrTreeRoot leafN leafD).2 =
      ∑ b : Fin lGkr → Bool, leafN b / leafD b := by
  have hsum : 0 + gkrSpecsAritySum (gkrLayerSchedule lGkr).toList = lGkr := by
    rw [Nat.zero_add, (gkrLayerSchedule_valid lGkr).2]
  obtain ⟨hrootNe, hrootSum⟩ := gkrFoldList_ratSum 0 (gkrLayerSchedule lGkr).toList
    (gkrLayerSchedule_valid lGkr).1 (castCube hsum leafN) (castCube hsum leafD) (fun b => hne _)
  refine ⟨hrootNe Fin.elim0, ?_⟩
  have huniq : ∀ f : (Fin 0 → Bool) → Fp5Model, (∑ u : Fin 0 → Bool, f u) = f Fin.elim0 := fun f => by
    rw [Finset.sum_eq_single Fin.elim0]
    · intro u _ hu; exact absurd (funext fun i => Fin.elim0 i) hu
    · intro h; exact absurd (Finset.mem_univ _) h
  change (gkrFoldList 0 (gkrLayerSchedule lGkr).toList (castCube hsum leafN) (castCube hsum leafD)).1 Fin.elim0 /
    (gkrFoldList 0 (gkrLayerSchedule lGkr).toList (castCube hsum leafN) (castCube hsum leafD)).2 Fin.elim0 = _
  rw [← huniq (fun u =>
      (gkrFoldList 0 (gkrLayerSchedule lGkr).toList (castCube hsum leafN) (castCube hsum leafD)).1 u /
      (gkrFoldList 0 (gkrLayerSchedule lGkr).toList (castCube hsum leafN) (castCube hsum leafD)).2 u),
      hrootSum]
  exact castCube_div_sum hsum leafN leafD

/-- Flatten a nested `(bHi : Fin (m - 2) → Bool, bSlot : Fin 4 → Bool)` leaf table onto the
`(m + 2)`-bit GKR leaf hypercube (`b[0..3] = bSlot`, `b[4..m+1] = bHi`). -/
def flattenLeafTable {m : ℕ} (hm : 2 ≤ m)
    (f : (Fin (m - 2) → Bool) → (Fin 4 → Bool) → Fp5Model)
    (b : Fin (m + 2) → Bool) : Fp5Model :=
  f (fun j => b ⟨4 + j.val, by omega⟩) (fun i => b ⟨i.val, by omega⟩)

private def splitLeafEquiv {m : ℕ} (hm : 2 ≤ m) :
    ((Fin (m - 2) → Bool) × (Fin 4 → Bool)) ≃ (Fin (m + 2) → Bool) where
  toFun p k := if h : k.val < 4 then p.2 ⟨k.val, h⟩ else p.1 ⟨k.val - 4, by omega⟩
  invFun b := (fun j => b ⟨4 + j.val, by omega⟩, fun i => b ⟨i.val, by omega⟩)
  left_inv p := by
    apply Prod.ext
    · funext j; simp only [show ¬ (4 + j.val < 4) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    · funext i; simp only [i.isLt, ↓reduceDIte]
  right_inv b := by
    funext k
    by_cases hk : k.val < 4
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp; omega

theorem flattenLeafTable_sum {m : ℕ} (hm : 2 ≤ m)
    (f : (Fin (m - 2) → Bool) → (Fin 4 → Bool) → Fp5Model) :
    (∑ b : Fin (m + 2) → Bool, flattenLeafTable hm f b) =
      ∑ bHi : Fin (m - 2) → Bool, ∑ bSlot : Fin 4 → Bool, f bHi bSlot := by
  rw [← Equiv.sum_comp (splitLeafEquiv hm), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun bHi _ => Finset.sum_congr rfl fun bSlot _ => ?_
  unfold flattenLeafTable splitLeafEquiv
  simp only [Equiv.coe_fn_mk]
  congr 1
  · funext j; simp only [show ¬ (4 + j.val < 4) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  · funext i; simp only [i.isLt, ↓reduceDIte]

private theorem splitLeafEquiv_lt4 {m : ℕ} (hm : 2 ≤ m)
    (bHi : Fin (m - 2) → Bool) (bSlot : Fin 4 → Bool) (i : Fin 4) :
    splitLeafEquiv hm (bHi, bSlot) ⟨i.val, by omega⟩ = bSlot i := by
  unfold splitLeafEquiv; simp only [Equiv.coe_fn_mk, i.isLt, ↓reduceDIte]

private theorem splitLeafEquiv_ge4 {m : ℕ} (hm : 2 ≤ m)
    (bHi : Fin (m - 2) → Bool) (bSlot : Fin 4 → Bool) (j : Fin (m - 2)) :
    splitLeafEquiv hm (bHi, bSlot) ⟨4 + j.val, by omega⟩ = bHi j := by
  unfold splitLeafEquiv
  simp only [Equiv.coe_fn_mk, show ¬ (4 + j.val < 4) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]

private def splitFin4Equiv {m : ℕ} (hm : 2 ≤ m) : Fin 4 ⊕ Fin (m - 2) ≃ Fin (m + 2) where
  toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun j => ⟨4 + j.val, by omega⟩)
  invFun k := if h : k.val < 4 then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - 4, by omega⟩
  left_inv s := by
    cases s with
    | inl i => simp only [Sum.elim_inl, i.isLt, ↓reduceDIte]
    | inr j => simp only [Sum.elim_inr, show ¬ (4 + j.val < 4) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  right_inv k := by
    by_cases hk : k.val < 4
    · simp only [hk, ↓reduceDIte, Sum.elim_inl]
    · simp only [hk, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega

theorem flattenLeafTable_mleEval {m : ℕ} (hm : 2 ≤ m)
    (f : (Fin (m - 2) → Bool) → (Fin 4 → Bool) → Fp5Model)
    (rLu : Array GoldilocksExt5) (hr : rLu.size = m + 2) :
    Multilinear.mleEval (flattenLeafTable hm f) (Qrom.arrayToFinExt5 (m + 2) rLu) =
    Multilinear.mleEval
      (fun bHi => Multilinear.mleEval (f bHi) (fun i : Fin 4 => ((rLu.extract 0 4)[i.val]!).toModel))
      (Qrom.arrayToFinExt5 (m - 2) (rLu.extract 4 rLu.size)) := by
  unfold Multilinear.mleEval
  rw [← Equiv.sum_comp (splitLeafEquiv hm), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun bHi _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun bSlot _ => ?_
  have hf : flattenLeafTable hm f (splitLeafEquiv hm (bHi, bSlot)) = f bHi bSlot := by
    unfold flattenLeafTable
    congr 1
    · funext j; exact splitLeafEquiv_ge4 hm bHi bSlot j
    · funext i; exact splitLeafEquiv_lt4 hm bHi bSlot i
  have heq : Multilinear.eqPoly (fun k => bitF (splitLeafEquiv hm (bHi, bSlot) k))
      (Qrom.arrayToFinExt5 (m + 2) rLu) =
      Multilinear.eqPoly (fun i => bitF (bSlot i))
        (fun i : Fin 4 => ((rLu.extract 0 4)[i.val]!).toModel) *
      Multilinear.eqPoly (fun j => bitF (bHi j))
        (Qrom.arrayToFinExt5 (m - 2) (rLu.extract 4 rLu.size)) := by
    unfold Multilinear.eqPoly
    let term : Fin (m + 2) → Fp5Model := fun k =>
      (1 - bitF (splitLeafEquiv hm (bHi, bSlot) k)) * (1 - Qrom.arrayToFinExt5 (m + 2) rLu k) +
      bitF (splitLeafEquiv hm (bHi, bSlot) k) * Qrom.arrayToFinExt5 (m + 2) rLu k
    change (∏ k : Fin (m + 2), term k) = _
    rw [← Equiv.prod_comp (splitFin4Equiv hm) term, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hfi : splitFin4Equiv hm (Sum.inl i) = ⟨i.val, by omega⟩ := rfl
      have hr0 : (rLu.extract 0 4)[i.val]! = rLu[i.val]! := by
        have hsz : (rLu.extract 0 4).size = 4 := by simp [Array.size_extract, hr]; omega
        rw [getElem!_pos (rLu.extract 0 4) i.val (by omega), Array.getElem_extract]
        simp [getElem!_pos rLu i.val (by omega)]
      dsimp only [term]
      rw [hfi, splitLeafEquiv_lt4 hm bHi bSlot i, hr0]; rfl
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hfj : splitFin4Equiv hm (Sum.inr j) = ⟨4 + j.val, by omega⟩ := rfl
      have hr4 : (rLu.extract 4 rLu.size)[j.val]! = rLu[4 + j.val]! := by
        have hsz : (rLu.extract 4 rLu.size).size = m - 2 := by simp [Array.size_extract, hr]
        rw [getElem!_pos (rLu.extract 4 rLu.size) j.val (by omega), Array.getElem_extract,
            ← getElem!_pos rLu (4 + j.val) (by omega)]
      dsimp only [term]
      rw [hfj, splitLeafEquiv_ge4 hm bHi bSlot j]
      unfold Qrom.arrayToFinExt5
      rw [hr4]
  rw [hf, heq]; ring

/-! ## 2. Model Refinements (`gate2Ary`, `gate4Ary`, `foldPair`, `mleEval` Cons/Cons2) -/

/-- Mathematical binary GKR gate in `Fp5Model`. -/
def gate2AryM (n0 n1 d0 d1 lam : Fp5Model) : Fp5Model :=
  (n0 * d1 + n1 * d0) + lam * (d0 * d1)

/-- Mathematical `4`-ary GKR gate in `Fp5Model`. -/
def gate4AryM (n0 n1 n2 n3 d0 d1 d2 d3 lam : Fp5Model) : Fp5Model :=
  ((n0 * d1 + n1 * d0) * (d2 * d3) + (n2 * d3 + n3 * d2) * (d0 * d1)) +
  lam * ((d0 * d1) * (d2 * d3))

/-- Mathematical linear pair fold `(1 - b0) * v0 + b0 * v1`. -/
@[inline] def foldPairM (b0 v0 v1 : Fp5Model) : Fp5Model :=
  (1 - b0) * v0 + b0 * v1

theorem gate2Ary_toModel (n0 n1 d0 d1 lam : GoldilocksExt5) :
    (gate2Ary n0 n1 d0 d1 lam).toModel =
    gate2AryM n0.toModel n1.toModel d0.toModel d1.toModel lam.toModel := by
  unfold gate2Ary gate2AryM
  simp only [ext5_toModel_add, ext5_toModel_mul]

theorem gate4Ary_toModel (n0 n1 n2 n3 d0 d1 d2 d3 lam : GoldilocksExt5) :
    (gate4Ary n0 n1 n2 n3 d0 d1 d2 d3 lam).toModel =
    gate4AryM n0.toModel n1.toModel n2.toModel n3.toModel d0.toModel d1.toModel d2.toModel d3.toModel lam.toModel := by
  unfold gate4Ary gate4AryM
  simp only [ext5_toModel_add, ext5_toModel_mul]

theorem foldPair_toModel (b0 v0 v1 : GoldilocksExt5) :
    (Cryptix.CertiWHIR.foldPair b0 v0 v1).toModel = foldPairM b0.toModel v0.toModel v1.toModel := by
  unfold Cryptix.CertiWHIR.foldPair foldPairM
  simp only [ext5_toModel_add, ext5_toModel_sub, ext5_toModel_mul, ext5_toModel_one]

theorem foldQuad_toModel (v0 v1 v2 v3 b0 b1 : GoldilocksExt5) :
    (foldQuad v0 v1 v2 v3 b0 b1).toModel =
    foldQuadM v0.toModel v1.toModel v2.toModel v3.toModel b0.toModel b1.toModel :=
  foldQuad_refines v0 v1 v2 v3 b0 b1

/-- Exact `FractionLE` Schwartz-Zippel bound (`≤ 1 / p^5`) for `foldPairM` difference. -/
theorem foldPair_schwartz_zippel {a0 a1 : Fp5Model} (hne : a0 ≠ 0 ∨ a1 ≠ 0) :
    FractionLE (fun b0 : Fp5Model => foldPairM b0 a0 a1 = 0)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  have heq : ∀ b0, foldPairM b0 a0 a1 = a0 + b0 * (a1 - a0) := fun b0 => by unfold foldPairM; ring
  by_cases hdiff : a1 - a0 = 0
  · have ha0 : a0 ≠ 0 := by
      have haeq : a1 = a0 := sub_eq_zero.mp hdiff
      rcases hne with h | h <;> [exact h; exact haeq ▸ h]
    refine ⟨∅, by positivity, fun b0 hb0 => False.elim ?_⟩
    dsimp only at hb0
    rw [heq, hdiff, mul_zero, add_zero] at hb0
    exact ha0 hb0
  · exact (linear_sep_schwartz_zippel hdiff).mono_left fun b0 hb0 => by rw [← heq]; exact hb0

/-- Exact `mleEval` decomposition along `Fin.cons b0 u` (`arity = 1`). -/
theorem mleEval_cons {d : ℕ} (f : (Fin (d + 1) → Bool) → Fp5Model)
    (b0 : Fp5Model) (u : Fin d → Fp5Model) :
    Multilinear.mleEval f (Fin.cons b0 u) =
    foldPairM b0 (Multilinear.mleEval (fun v => f (Fin.cons false v)) u)
      (Multilinear.mleEval (fun v => f (Fin.cons true v)) u) := by
  rw [← mleEval_foldFirst b0 f u]
  unfold Multilinear.mleEval foldFirst foldPairM
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact `mleEval` decomposition along `cons2 b0 b1 u` (`arity = 2`). -/
theorem mleEval_cons2 {d : ℕ} (f : (Fin (d + 2) → Bool) → Fp5Model)
    (b0 b1 : Fp5Model) (u : Fin d → Fp5Model) :
    Multilinear.mleEval f (cons2 b0 b1 u) =
    foldQuadM
      (Multilinear.mleEval (fun v => f (cons2 false false v)) u)
      (Multilinear.mleEval (fun v => f (cons2 true false v)) u)
      (Multilinear.mleEval (fun v => f (cons2 false true v)) u)
      (Multilinear.mleEval (fun v => f (cons2 true true v)) u) b0 b1 := by
  unfold cons2 foldQuadM
  rw [mleEval_cons, mleEval_cons, mleEval_cons]
  unfold foldPairM; ring

/-- `HasCoordDeg 1` for `eqPoly r` on the right argument. -/
private theorem hasCoordDeg_eqPoly_r {d : ℕ} (r : Fin d → Fp5Model) :
    HasCoordDeg 1 (fun u : Fin d → Fp5Model => Multilinear.eqPoly r u) := by
  intro x i
  let pRest : Fp5Model := ∏ j ∈ Finset.univ.erase i, ((1 - r j) * (1 - x j) + r j * x j)
  refine ⟨C (pRest * (1 - r i)) + C (pRest * (2 * r i - 1)) * X, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le (by simp only [natDegree_C, zero_le]) ?_)
    refine natDegree_mul_le.trans ?_
    simp only [natDegree_C, zero_add]
    exact natDegree_X_le
  · intro t
    dsimp only
    unfold Multilinear.eqPoly
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        ((1 - r j) * (1 - Function.update x i t j) + r j * Function.update x i t j)) = pRest := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    ring

private theorem hasCoordDeg_add_eq {n d : ℕ} {F G : (Fin n → Fp5Model) → Fp5Model}
    (hF : HasCoordDeg d F) (hG : HasCoordDeg d G) : HasCoordDeg d (fun x => F x + G x) := by
  simpa [max_self] using hasCoordDeg_add hF hG

private theorem hasCoordDeg_zkBlend1 {d : ℕ} (f : (Fin d → Bool) → Fp5Model) (r : Fp5Model) :
    HasCoordDeg 1 (fun x : Fin (d + 1) → Fp5Model =>
      (1 - x (Fin.last d)) * Multilinear.mleEval f (fun i => x i.castSucc) +
      x (Fin.last d) * r) := by
  let fExt : (Fin (d + 1) → Bool) → Fp5Model := fun b =>
    if b (Fin.last d) then r else f (fun i => b i.castSucc)
  have heq : (fun x : Fin (d + 1) → Fp5Model =>
      (1 - x (Fin.last d)) * Multilinear.mleEval f (fun i => x i.castSucc) +
      x (Fin.last d) * r) = fun x => Multilinear.mleEval fExt x := by
    funext x
    unfold Multilinear.mleEval
    let e : ((Fin d → Bool) × Bool) ≃ (Fin (d + 1) → Bool) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun b => (fun i => b i.castSucc, b (Fin.last d))
        left_inv := fun ⟨bHi, bm⟩ => Prod.ext
          (funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) bm bHi i)
          (Fin.snoc_last (α := fun _ => Bool) bm bHi)
        right_inv := fun b => funext fun i =>
          Fin.lastCases (by simp) (fun j => by simp) i }
    symm
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ bHi : Fin d → Bool,
        (∑ bm : Bool, fExt (e (bHi, bm)) * Multilinear.eqPoly (fun i => bitF (e (bHi, bm) i)) x) =
        (1 - x (Fin.last d)) * (f bHi * Multilinear.eqPoly (fun i => bitF (bHi i)) (fun i => x i.castSucc)) +
        x (Fin.last d) * (r * Multilinear.eqPoly (fun i => bitF (bHi i)) (fun i => x i.castSucc)) := fun bHi => by
      rw [Fintype.sum_bool]
      have h0 : Multilinear.eqPoly (fun i => bitF (e (bHi, false) i)) x =
          Multilinear.eqPoly (fun i => bitF (bHi i)) (fun i => x i.castSucc) * (1 - x (Fin.last d)) := by
        unfold Multilinear.eqPoly; rw [Fin.prod_univ_castSucc]
        simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, bitF, Bool.false_eq_true, ↓reduceIte]
        ring
      have h1 : Multilinear.eqPoly (fun i => bitF (e (bHi, true) i)) x =
          Multilinear.eqPoly (fun i => bitF (bHi i)) (fun i => x i.castSucc) * x (Fin.last d) := by
        unfold Multilinear.eqPoly; rw [Fin.prod_univ_castSucc]
        simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, bitF, ↓reduceIte]
        ring
      rw [h0, h1]
      simp only [fExt, e, Equiv.coe_fn_mk, Fin.snoc_last, Fin.snoc_castSucc, Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum1 : (∑ bHi : Fin d → Bool,
        Multilinear.eqPoly (fun i => bitF (bHi i)) (fun i => x i.castSucc)) = 1 := by
      have h := Multilinear.mleEval_const (F := Fp5Model) (1 : Fp5Model) (fun i => x i.castSucc)
      simpa [Multilinear.mleEval] using h
    rw [hsum1, mul_one]
  rw [heq]
  exact hasCoordDeg_of_isMultilinear (mleEval_isMultilinear fExt)

/-! ## 3. Single-Layer Transparent GKR Extraction (Binary `deg = 3` & `4`-Ary `deg = 5`) -/

/-- Transparent binary GKR layer integrand (`HasCoordDeg 3`) over `u : Fin d → Fp5Model`. -/
def gkr2IntegrandTrans {d : ℕ} (cN cD : (Fin (d + 1) → Bool) → Fp5Model)
    (rCur : Fin d → Fp5Model) (lam : Fp5Model) (u : Fin d → Fp5Model) : Fp5Model :=
  Multilinear.eqPoly rCur u *
    gate2AryM
      (Multilinear.mleEval (fun v => cN (Fin.cons false v)) u)
      (Multilinear.mleEval (fun v => cN (Fin.cons true v)) u)
      (Multilinear.mleEval (fun v => cD (Fin.cons false v)) u)
      (Multilinear.mleEval (fun v => cD (Fin.cons true v)) u) lam

theorem gkr2IntegrandTrans_hasCoordDeg {d : ℕ} (cN cD : (Fin (d + 1) → Bool) → Fp5Model)
    (rCur : Fin d → Fp5Model) (lam : Fp5Model) :
    HasCoordDeg 3 (gkr2IntegrandTrans cN cD rCur lam) := by
  unfold gkr2IntegrandTrans gate2AryM
  have hn0 := hasCoordDeg_of_isMultilinear (mleEval_isMultilinear (fun v => cN (Fin.cons false v)))
  have hn1 := hasCoordDeg_of_isMultilinear (mleEval_isMultilinear (fun v => cN (Fin.cons true v)))
  have hd0 := hasCoordDeg_of_isMultilinear (mleEval_isMultilinear (fun v => cD (Fin.cons false v)))
  have hd1 := hasCoordDeg_of_isMultilinear (mleEval_isMultilinear (fun v => cD (Fin.cons true v)))
  have hnum := hasCoordDeg_add_eq (hasCoordDeg_mul hn0 hd1) (hasCoordDeg_mul hn1 hd0)
  have hden : HasCoordDeg 2 (fun u => lam * (Multilinear.mleEval (fun v => cD (Fin.cons false v)) u *
      Multilinear.mleEval (fun v => cD (Fin.cons true v)) u)) := by
    simpa using hasCoordDeg_mul (hasCoordDeg_const lam) (hasCoordDeg_mul hd0 hd1)
  exact hasCoordDeg_mul (hasCoordDeg_eqPoly_r rCur) (hasCoordDeg_add_eq hnum hden)

theorem gkr2IntegrandTrans_hypercubeSum {d : ℕ} (cN cD : (Fin (d + 1) → Bool) → Fp5Model)
    (rCur : Fin d → Fp5Model) (lam : Fp5Model) :
    (∑ u : Fin d → Bool, gkr2IntegrandTrans cN cD rCur lam (fun i => bitF (u i))) =
    Multilinear.mleEval (gkrStep2Num cN cD) rCur +
    lam * Multilinear.mleEval (gkrStep2Den cD) rCur := by
  unfold gkr2IntegrandTrans gate2AryM
  simp_rw [mleEval_bool]
  unfold gkrStep2Num gkrStep2Den Multilinear.mleEval
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eqPoly_comm rCur (fun i => bitF (u i))]
  ring

/-- Transparent `4`-ary GKR layer integrand (`HasCoordDeg 5`) over `u : Fin d → Fp5Model`. -/
def gkr4IntegrandTrans {d : ℕ} (cN cD : (Fin (d + 2) → Bool) → Fp5Model)
    (rCur : Fin d → Fp5Model) (lam : Fp5Model) (u : Fin d → Fp5Model) : Fp5Model :=
  Multilinear.eqPoly rCur u *
    gate4AryM
      (Multilinear.mleEval (fun v => cN (cons2 false false v)) u)
      (Multilinear.mleEval (fun v => cN (cons2 true false v)) u)
      (Multilinear.mleEval (fun v => cN (cons2 false true v)) u)
      (Multilinear.mleEval (fun v => cN (cons2 true true v)) u)
      (Multilinear.mleEval (fun v => cD (cons2 false false v)) u)
      (Multilinear.mleEval (fun v => cD (cons2 true false v)) u)
      (Multilinear.mleEval (fun v => cD (cons2 false true v)) u)
      (Multilinear.mleEval (fun v => cD (cons2 true true v)) u) lam

theorem gkr4IntegrandTrans_hasCoordDeg {d : ℕ} (cN cD : (Fin (d + 2) → Bool) → Fp5Model)
    (rCur : Fin d → Fp5Model) (lam : Fp5Model) :
    HasCoordDeg 5 (gkr4IntegrandTrans cN cD rCur lam) := by
  unfold gkr4IntegrandTrans gate4AryM
  have hn0 := hasCoordDeg_of_isMultilinear (mleEval_isMultilinear (fun v => cN (cons2 false false v)))
  have hn1 := hasCoordDeg_of_isMultilinear (mleEval_isMultilinear (fun v => cN (cons2 true false v)))
  have hn2 := hasCoordDeg_of_isMultilinear (mleEval_isMultilinear (fun v => cN (cons2 false true v)))
  have hn3 := hasCoordDeg_of_isMultilinear (mleEval_isMultilinear (fun v => cN (cons2 true true v)))
  have hd0 := hasCoordDeg_of_isMultilinear (mleEval_isMultilinear (fun v => cD (cons2 false false v)))
  have hd1 := hasCoordDeg_of_isMultilinear (mleEval_isMultilinear (fun v => cD (cons2 true false v)))
  have hd2 := hasCoordDeg_of_isMultilinear (mleEval_isMultilinear (fun v => cD (cons2 false true v)))
  have hd3 := hasCoordDeg_of_isMultilinear (mleEval_isMultilinear (fun v => cD (cons2 true true v)))
  have hd01 := hasCoordDeg_mul hd0 hd1
  have hd23 := hasCoordDeg_mul hd2 hd3
  have ha := hasCoordDeg_mul (hasCoordDeg_add_eq (hasCoordDeg_mul hn0 hd1) (hasCoordDeg_mul hn1 hd0)) hd23
  have hb := hasCoordDeg_mul (hasCoordDeg_add_eq (hasCoordDeg_mul hn2 hd3) (hasCoordDeg_mul hn3 hd2)) hd01
  have hden : HasCoordDeg 4 (fun u => lam *
      ((Multilinear.mleEval (fun v => cD (cons2 false false v)) u *
        Multilinear.mleEval (fun v => cD (cons2 true false v)) u) *
       (Multilinear.mleEval (fun v => cD (cons2 false true v)) u *
        Multilinear.mleEval (fun v => cD (cons2 true true v)) u))) := by
    simpa using hasCoordDeg_mul (hasCoordDeg_const lam) (hasCoordDeg_mul hd01 hd23)
  exact hasCoordDeg_mul (hasCoordDeg_eqPoly_r rCur) (hasCoordDeg_add_eq (hasCoordDeg_add_eq ha hb) hden)

theorem gkr4IntegrandTrans_hypercubeSum {d : ℕ} (cN cD : (Fin (d + 2) → Bool) → Fp5Model)
    (rCur : Fin d → Fp5Model) (lam : Fp5Model) :
    (∑ u : Fin d → Bool, gkr4IntegrandTrans cN cD rCur lam (fun i => bitF (u i))) =
    Multilinear.mleEval (gkrStep4Num cN cD) rCur +
    lam * Multilinear.mleEval (gkrStep4Den cD) rCur := by
  unfold gkr4IntegrandTrans gate4AryM
  simp_rw [mleEval_bool]
  unfold gkrStep4Num gkrStep4Den Multilinear.mleEval
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eqPoly_comm rCur (fun i => bitF (u i))]
  ring

/-- Bad linear-combination event on GKR layer challenge `lam` (`≤ 1 / p^5`). -/
def BadGkrLam (lhsN lhsD rhsN rhsD lam : Fp5Model) : Prop :=
  lhsD ≠ rhsD ∧ (lhsN - rhsN) + lam * (lhsD - rhsD) = 0

theorem badGkrLam_bound (lhsN lhsD rhsN rhsD : Fp5Model) :
    FractionLE (fun lam => BadGkrLam lhsN lhsD rhsN rhsD lam)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  by_cases hd : lhsD - rhsD = 0
  · refine ⟨∅, by positivity, fun _ h => False.elim (h.1 (sub_eq_zero.mp hd))⟩
  · exact (linear_sep_schwartz_zippel hd).mono_left fun _ h => h.2

/-- Bad binary child-fold event on `b0` (`≤ 2 / p^5`: union of `N` and `D` folds). -/
def BadGkrFold2 (hn0 hn1 hd0 hd1 tn0 tn1 td0 td1 b0 : Fp5Model) : Prop :=
  ((hn0 ≠ tn0 ∨ hn1 ≠ tn1) ∧ foldPairM b0 (hn0 - tn0) (hn1 - tn1) = 0) ∨
  ((hd0 ≠ td0 ∨ hd1 ≠ td1) ∧ foldPairM b0 (hd0 - td0) (hd1 - td1) = 0)

private theorem fractionLE_or {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : α → Prop} {e₁ e₂ : ℝ} (h1 : FractionLE P e₁) (h2 : FractionLE Q e₂) :
    FractionLE (fun x => P x ∨ Q x) (e₁ + e₂) := by
  rcases h1 with ⟨B1, hB1, hm1⟩
  rcases h2 with ⟨B2, hB2, hm2⟩
  refine ⟨B1 ∪ B2, ?_, fun x hx => ?_⟩
  · calc ((B1 ∪ B2).card : ℝ)
        ≤ (B1.card : ℝ) + (B2.card : ℝ) := by exact_mod_cast Finset.card_union_le B1 B2
      _ ≤ e₁ * Fintype.card α + e₂ * Fintype.card α := add_le_add hB1 hB2
      _ = (e₁ + e₂) * Fintype.card α := by ring
  · rcases hx with hp | hq
    · exact Finset.mem_union_left B2 (hm1 x hp)
    · exact Finset.mem_union_right B1 (hm2 x hq)

theorem badGkrFold2_bound (hn0 hn1 hd0 hd1 tn0 tn1 td0 td1 : Fp5Model) :
    FractionLE (fun b0 => BadGkrFold2 hn0 hn1 hd0 hd1 tn0 tn1 td0 td1 b0)
      ((2 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  have h1 : FractionLE (fun b0 => (hn0 ≠ tn0 ∨ hn1 ≠ tn1) ∧ foldPairM b0 (hn0 - tn0) (hn1 - tn1) = 0)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
    by_cases h : hn0 - tn0 ≠ 0 ∨ hn1 - tn1 ≠ 0
    · exact (foldPair_schwartz_zippel h).mono_left fun _ hb => hb.2
    · refine ⟨∅, by positivity, fun _ hb => False.elim (h ?_)⟩
      rcases hb.1 with h0 | h1 <;> [exact Or.inl (sub_ne_zero.mpr h0); exact Or.inr (sub_ne_zero.mpr h1)]
  have h2 : FractionLE (fun b0 => (hd0 ≠ td0 ∨ hd1 ≠ td1) ∧ foldPairM b0 (hd0 - td0) (hd1 - td1) = 0)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
    by_cases h : hd0 - td0 ≠ 0 ∨ hd1 - td1 ≠ 0
    · exact (foldPair_schwartz_zippel h).mono_left fun _ hb => hb.2
    · refine ⟨∅, by positivity, fun _ hb => False.elim (h ?_)⟩
      rcases hb.1 with h0 | h1 <;> [exact Or.inl (sub_ne_zero.mpr h0); exact Or.inr (sub_ne_zero.mpr h1)]
  have hu := fractionLE_or h1 h2
  have hadd : (1 : ℝ) / (Goldilocks.order : ℝ) ^ 5 + (1 : ℝ) / (Goldilocks.order : ℝ) ^ 5 =
      (2 : ℝ) / (Goldilocks.order : ℝ) ^ 5 := by ring
  rw [hadd] at hu
  exact hu

/-- Bad `4`-ary child-fold event on `(b0, b1)` (`≤ 4 / p^5`: union of `N` and `D` quad folds). -/
def BadGkrFold4 (hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3 tn0 tn1 tn2 tn3 td0 td1 td2 td3 : Fp5Model)
    (b : Fin 2 → Fp5Model) : Prop :=
  ((hn0 ≠ tn0 ∨ hn1 ≠ tn1 ∨ hn2 ≠ tn2 ∨ hn3 ≠ tn3) ∧
    foldQuadM (hn0 - tn0) (hn1 - tn1) (hn2 - tn2) (hn3 - tn3) (b 0) (b 1) = 0) ∨
  ((hd0 ≠ td0 ∨ hd1 ≠ td1 ∨ hd2 ≠ td2 ∨ hd3 ≠ td3) ∧
    foldQuadM (hd0 - td0) (hd1 - td1) (hd2 - td2) (hd3 - td3) (b 0) (b 1) = 0)

theorem badGkrFold4_bound (hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3 tn0 tn1 tn2 tn3 td0 td1 td2 td3 : Fp5Model) :
    FractionLE (BadGkrFold4 hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3 tn0 tn1 tn2 tn3 td0 td1 td2 td3)
      ((4 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  have h1 : FractionLE (fun b : Fin 2 → Fp5Model =>
      (hn0 ≠ tn0 ∨ hn1 ≠ tn1 ∨ hn2 ≠ tn2 ∨ hn3 ≠ tn3) ∧
      foldQuadM (hn0 - tn0) (hn1 - tn1) (hn2 - tn2) (hn3 - tn3) (b 0) (b 1) = 0)
      ((2 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
    by_cases h : hn0 - tn0 ≠ 0 ∨ hn1 - tn1 ≠ 0 ∨ hn2 - tn2 ≠ 0 ∨ hn3 - tn3 ≠ 0
    · exact (foldQuad_schwartz_zippel h).mono_left fun _ hb => hb.2
    · refine ⟨∅, by positivity, fun _ hb => False.elim (h ?_)⟩
      rcases hb.1 with h0 | h1 | h2 | h3
      · exact Or.inl (sub_ne_zero.mpr h0)
      · exact Or.inr (Or.inl (sub_ne_zero.mpr h1))
      · exact Or.inr (Or.inr (Or.inl (sub_ne_zero.mpr h2)))
      · exact Or.inr (Or.inr (Or.inr (sub_ne_zero.mpr h3)))
  have h2 : FractionLE (fun b : Fin 2 → Fp5Model =>
      (hd0 ≠ td0 ∨ hd1 ≠ td1 ∨ hd2 ≠ td2 ∨ hd3 ≠ td3) ∧
      foldQuadM (hd0 - td0) (hd1 - td1) (hd2 - td2) (hd3 - td3) (b 0) (b 1) = 0)
      ((2 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
    by_cases h : hd0 - td0 ≠ 0 ∨ hd1 - td1 ≠ 0 ∨ hd2 - td2 ≠ 0 ∨ hd3 - td3 ≠ 0
    · exact (foldQuad_schwartz_zippel h).mono_left fun _ hb => hb.2
    · refine ⟨∅, by positivity, fun _ hb => False.elim (h ?_)⟩
      rcases hb.1 with h0 | h1 | h2 | h3
      · exact Or.inl (sub_ne_zero.mpr h0)
      · exact Or.inr (Or.inl (sub_ne_zero.mpr h1))
      · exact Or.inr (Or.inr (Or.inl (sub_ne_zero.mpr h2)))
      · exact Or.inr (Or.inr (Or.inr (sub_ne_zero.mpr h3)))
  have hu := fractionLE_or h1 h2
  have hadd : (2 : ℝ) / (Goldilocks.order : ℝ) ^ 5 + (2 : ℝ) / (Goldilocks.order : ℝ) ^ 5 =
      (4 : ℝ) / (Goldilocks.order : ℝ) ^ 5 := by ring
  rw [hadd] at hu
  exact hu

/-- **Single-Layer Transparent Binary (`arity = 1, deg = 3`) GKR Extraction:** -/
theorem gkrLayer2_extract_trans {d : ℕ}
    (cN cD : (Fin (d + 1) → Bool) → Fp5Model)
    {rCur uL : Fin d → Fp5Model} {vNum vDen lam hn0 hn1 hd0 hd1 b0 : Fp5Model}
    {tr : Transcript Fp5Model[X] (fun _ => Fp5Model) d}
    (hchk : scChecks 3 (vNum + lam * vDen) tr)
    (hchals : scChals tr = List.ofFn uL)
    (hclm : scClaim (vNum + lam * vDen) tr =
      Multilinear.eqPoly rCur uL * gate2AryM hn0 hn1 hd0 hd1 lam)
    (hchildN : foldPairM b0 hn0 hn1 = Multilinear.mleEval cN (Fin.cons b0 uL))
    (hchildD : foldPairM b0 hd0 hd1 = Multilinear.mleEval cD (Fin.cons b0 uL))
    (hnoLam : ¬ BadGkrLam vNum vDen
      (Multilinear.mleEval (gkrStep2Num cN cD) rCur)
      (Multilinear.mleEval (gkrStep2Den cD) rCur) lam)
    (hnoFlip : ¬ SumcheckHasFlip 3
      (partialHypercubeSum (gkr2IntegrandTrans cN cD rCur lam)) (vNum + lam * vDen) tr)
    (hnoFold : ¬ BadGkrFold2 hn0 hn1 hd0 hd1
      (Multilinear.mleEval (fun v => cN (Fin.cons false v)) uL)
      (Multilinear.mleEval (fun v => cN (Fin.cons true v)) uL)
      (Multilinear.mleEval (fun v => cD (Fin.cons false v)) uL)
      (Multilinear.mleEval (fun v => cD (Fin.cons true v)) uL) b0) :
    vNum = Multilinear.mleEval (gkrStep2Num cN cD) rCur ∧
    vDen = Multilinear.mleEval (gkrStep2Den cD) rCur := by
  set tn0 := Multilinear.mleEval (fun v => cN (Fin.cons false v)) uL
  set tn1 := Multilinear.mleEval (fun v => cN (Fin.cons true v)) uL
  set td0 := Multilinear.mleEval (fun v => cD (Fin.cons false v)) uL
  set td1 := Multilinear.mleEval (fun v => cD (Fin.cons true v)) uL
  rw [mleEval_cons] at hchildN hchildD
  have hfn : foldPairM b0 (hn0 - tn0) (hn1 - tn1) = 0 := by
    unfold foldPairM at hchildN ⊢; linear_combination hchildN
  have hfd : foldPairM b0 (hd0 - td0) (hd1 - td1) = 0 := by
    unfold foldPairM at hchildD ⊢; linear_combination hchildD
  have hnEq : hn0 = tn0 ∧ hn1 = tn1 := by
    by_contra hne; push Not at hne
    have hor : hn0 ≠ tn0 ∨ hn1 ≠ tn1 := by by_cases h0 : hn0 = tn0; exact Or.inr (hne h0); exact Or.inl h0
    exact hnoFold (Or.inl ⟨hor, hfn⟩)
  have hdEq : hd0 = td0 ∧ hd1 = td1 := by
    by_contra hne; push Not at hne
    have hor : hd0 ≠ td0 ∨ hd1 ≠ td1 := by by_cases h0 : hd0 = td0; exact Or.inr (hne h0); exact Or.inl h0
    exact hnoFold (Or.inr ⟨hor, hfd⟩)
  have hend : scClaim (vNum + lam * vDen) tr =
      partialHypercubeSum (gkr2IntegrandTrans cN cD rCur lam) (scChals tr) := by
    rw [hchals, partialHypercubeSum_full, hclm, hnEq.1, hnEq.2, hdEq.1, hdEq.2]; rfl
  have hinit := sumcheck_no_flip_implies_initial_eq tr hchk hend hnoFlip
  rw [partialHypercubeSum_nil, gkr2IntegrandTrans_hypercubeSum] at hinit
  have hlin : (vNum - Multilinear.mleEval (gkrStep2Num cN cD) rCur) +
      lam * (vDen - Multilinear.mleEval (gkrStep2Den cD) rCur) = 0 := by
    linear_combination hinit
  have hDeq : vDen = Multilinear.mleEval (gkrStep2Den cD) rCur := by
    by_contra hne; exact hnoLam ⟨hne, hlin⟩
  have hNeq : vNum = Multilinear.mleEval (gkrStep2Num cN cD) rCur := by
    rw [hDeq, sub_self, mul_zero, add_zero] at hlin; exact sub_eq_zero.mp hlin
  exact ⟨hNeq, hDeq⟩

/-- **Single-Layer Transparent `4`-Ary (`arity = 2, deg = 5`) GKR Extraction:** -/
theorem gkrLayer4_extract_trans {d : ℕ}
    (cN cD : (Fin (d + 2) → Bool) → Fp5Model)
    {rCur uL : Fin d → Fp5Model}
    {vNum vDen lam hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3 b0 b1 : Fp5Model}
    {tr : Transcript Fp5Model[X] (fun _ => Fp5Model) d}
    (hchk : scChecks 5 (vNum + lam * vDen) tr)
    (hchals : scChals tr = List.ofFn uL)
    (hclm : scClaim (vNum + lam * vDen) tr =
      Multilinear.eqPoly rCur uL * gate4AryM hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3 lam)
    (hchildN : foldQuadM hn0 hn1 hn2 hn3 b0 b1 = Multilinear.mleEval cN (cons2 b0 b1 uL))
    (hchildD : foldQuadM hd0 hd1 hd2 hd3 b0 b1 = Multilinear.mleEval cD (cons2 b0 b1 uL))
    (hnoLam : ¬ BadGkrLam vNum vDen
      (Multilinear.mleEval (gkrStep4Num cN cD) rCur)
      (Multilinear.mleEval (gkrStep4Den cD) rCur) lam)
    (hnoFlip : ¬ SumcheckHasFlip 5
      (partialHypercubeSum (gkr4IntegrandTrans cN cD rCur lam)) (vNum + lam * vDen) tr)
    (hnoFold : ¬ BadGkrFold4 hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3
      (Multilinear.mleEval (fun v => cN (cons2 false false v)) uL)
      (Multilinear.mleEval (fun v => cN (cons2 true false v)) uL)
      (Multilinear.mleEval (fun v => cN (cons2 false true v)) uL)
      (Multilinear.mleEval (fun v => cN (cons2 true true v)) uL)
      (Multilinear.mleEval (fun v => cD (cons2 false false v)) uL)
      (Multilinear.mleEval (fun v => cD (cons2 true false v)) uL)
      (Multilinear.mleEval (fun v => cD (cons2 false true v)) uL)
      (Multilinear.mleEval (fun v => cD (cons2 true true v)) uL)
      (fun i : Fin 2 => if i.val = 0 then b0 else b1)) :
    vNum = Multilinear.mleEval (gkrStep4Num cN cD) rCur ∧
    vDen = Multilinear.mleEval (gkrStep4Den cD) rCur := by
  set tn0 := Multilinear.mleEval (fun v => cN (cons2 false false v)) uL
  set tn1 := Multilinear.mleEval (fun v => cN (cons2 true false v)) uL
  set tn2 := Multilinear.mleEval (fun v => cN (cons2 false true v)) uL
  set tn3 := Multilinear.mleEval (fun v => cN (cons2 true true v)) uL
  set td0 := Multilinear.mleEval (fun v => cD (cons2 false false v)) uL
  set td1 := Multilinear.mleEval (fun v => cD (cons2 true false v)) uL
  set td2 := Multilinear.mleEval (fun v => cD (cons2 false true v)) uL
  set td3 := Multilinear.mleEval (fun v => cD (cons2 true true v)) uL
  rw [mleEval_cons2] at hchildN hchildD
  have hfn : foldQuadM (hn0 - tn0) (hn1 - tn1) (hn2 - tn2) (hn3 - tn3) b0 b1 = 0 := by
    unfold foldQuadM at hchildN ⊢; linear_combination hchildN
  have hfd : foldQuadM (hd0 - td0) (hd1 - td1) (hd2 - td2) (hd3 - td3) b0 b1 = 0 := by
    unfold foldQuadM at hchildD ⊢; linear_combination hchildD
  have hnEq : hn0 = tn0 ∧ hn1 = tn1 ∧ hn2 = tn2 ∧ hn3 = tn3 := by
    by_contra hne
    have hor : hn0 ≠ tn0 ∨ hn1 ≠ tn1 ∨ hn2 ≠ tn2 ∨ hn3 ≠ tn3 := by tauto
    exact hnoFold (Or.inl ⟨hor, by simpa using hfn⟩)
  have hdEq : hd0 = td0 ∧ hd1 = td1 ∧ hd2 = td2 ∧ hd3 = td3 := by
    by_contra hne
    have hor : hd0 ≠ td0 ∨ hd1 ≠ td1 ∨ hd2 ≠ td2 ∨ hd3 ≠ td3 := by tauto
    exact hnoFold (Or.inr ⟨hor, by simpa using hfd⟩)
  have hend : scClaim (vNum + lam * vDen) tr =
      partialHypercubeSum (gkr4IntegrandTrans cN cD rCur lam) (scChals tr) := by
    rw [hchals, partialHypercubeSum_full, hclm,
        hnEq.1, hnEq.2.1, hnEq.2.2.1, hnEq.2.2.2,
        hdEq.1, hdEq.2.1, hdEq.2.2.1, hdEq.2.2.2]; rfl
  have hinit := sumcheck_no_flip_implies_initial_eq tr hchk hend hnoFlip
  rw [partialHypercubeSum_nil, gkr4IntegrandTrans_hypercubeSum] at hinit
  have hlin : (vNum - Multilinear.mleEval (gkrStep4Num cN cD) rCur) +
      lam * (vDen - Multilinear.mleEval (gkrStep4Den cD) rCur) = 0 := by
    linear_combination hinit
  have hDeq : vDen = Multilinear.mleEval (gkrStep4Den cD) rCur := by
    by_contra hne; exact hnoLam ⟨hne, hlin⟩
  have hNeq : vNum = Multilinear.mleEval (gkrStep4Num cN cD) rCur := by
    rw [hDeq, sub_self, mul_zero, add_zero] at hlin; exact sub_eq_zero.mp hlin
  exact ⟨hNeq, hDeq⟩

/-- Per-round `RbrSound` bounds (`3/p^5` for binary, `5/p^5` for `4`-ary) for Transparent GKR layers. -/
theorem gkr2Trans_rbr_bound {d : ℕ} (cN cD : (Fin (d + 1) → Bool) → Fp5Model)
    (rCur : Fin d → Fp5Model) (vNum vDen lam : Fp5Model) :
    RbrSound d (sumcheckDoomed 3 (vNum + lam * vDen)
      (partialHypercubeSum (gkr2IntegrandTrans cN cD rCur lam)))
      (fun _ => (3 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  obtain ⟨_, hspec⟩ := sumcheckSpec_of_coordDeg (gkr2IntegrandTrans_hasCoordDeg cN cD rCur lam)
  exact hop4_gkr_layer_rbr_sound hspec _

theorem gkr4Trans_rbr_bound {d : ℕ} (cN cD : (Fin (d + 2) → Bool) → Fp5Model)
    (rCur : Fin d → Fp5Model) (vNum vDen lam : Fp5Model) :
    RbrSound d (sumcheckDoomed 5 (vNum + lam * vDen)
      (partialHypercubeSum (gkr4IntegrandTrans cN cD rCur lam)))
      (fun _ => (5 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  obtain ⟨_, hspec⟩ := sumcheckSpec_of_coordDeg (gkr4IntegrandTrans_hasCoordDeg cN cD rCur lam)
  exact hop4_gkr_layer_rbr_sound hspec _

/-! ## 4. Single-Layer ZK GKR Extraction (Binary `deg = 3` & `4`-Ary `deg = 5` over `(u, y)`) -/

/-- ZK binary GKR layer integrand (`HasCoordDeg 3`) over `x = (u, y) : Fin (d + 1) → Fp5Model`. -/
def gkr2IntegrandZk {d : ℕ} (cN cD : (Fin (d + 1) → Bool) → Fp5Model)
    (g : Nat → Fp5Model) (childOff polyOff : Nat)
    (rCur : Fin d → Fp5Model) (yCur lam : Fp5Model)
    (x : Fin (d + 1) → Fp5Model) : Fp5Model :=
  let u : Fin d → Fp5Model := fun i => x i.castSucc
  let y := x (Fin.last d)
  let bn0 := (1 - y) * Multilinear.mleEval (fun v => cN (Fin.cons false v)) u + y * g childOff
  let bn1 := (1 - y) * Multilinear.mleEval (fun v => cN (Fin.cons true v)) u + y * g (childOff + 1)
  let bd0 := (1 - y) * Multilinear.mleEval (fun v => cD (Fin.cons false v)) u + y * g (childOff + 2)
  let bd1 := (1 - y) * Multilinear.mleEval (fun v => cD (Fin.cons true v)) u + y * g (childOff + 3)
  (1 - yCur) * Multilinear.eqPoly (Fin.snoc rCur 0) x * gate2AryM bn0 bn1 bd0 bd1 lam +
  zookMaskEvalFin g polyOff 3 x

theorem gkr2IntegrandZk_hasCoordDeg {d : ℕ} (cN cD : (Fin (d + 1) → Bool) → Fp5Model)
    (g : Nat → Fp5Model) (childOff polyOff : Nat)
    (rCur : Fin d → Fp5Model) (yCur lam : Fp5Model) :
    HasCoordDeg 3 (gkr2IntegrandZk cN cD g childOff polyOff rCur yCur lam) := by
  unfold gkr2IntegrandZk gate2AryM
  have hn0 := hasCoordDeg_zkBlend1 (fun v => cN (Fin.cons false v)) (g childOff)
  have hn1 := hasCoordDeg_zkBlend1 (fun v => cN (Fin.cons true v)) (g (childOff + 1))
  have hd0 := hasCoordDeg_zkBlend1 (fun v => cD (Fin.cons false v)) (g (childOff + 2))
  have hd1 := hasCoordDeg_zkBlend1 (fun v => cD (Fin.cons true v)) (g (childOff + 3))
  have hnum := hasCoordDeg_add_eq (hasCoordDeg_mul hn0 hd1) (hasCoordDeg_mul hn1 hd0)
  have hden : HasCoordDeg 2 (fun x : Fin (d + 1) → Fp5Model => lam *
      (((1 - x (Fin.last d)) * Multilinear.mleEval (fun v => cD (Fin.cons false v)) (fun i => x i.castSucc) +
        x (Fin.last d) * g (childOff + 2)) *
       ((1 - x (Fin.last d)) * Multilinear.mleEval (fun v => cD (Fin.cons true v)) (fun i => x i.castSucc) +
        x (Fin.last d) * g (childOff + 3)))) := by
    simpa using hasCoordDeg_mul (hasCoordDeg_const lam) (hasCoordDeg_mul hd0 hd1)
  have heq : HasCoordDeg 1 (fun x : Fin (d + 1) → Fp5Model =>
      (1 - yCur) * Multilinear.eqPoly (Fin.snoc rCur 0) x) := by
    simpa using hasCoordDeg_mul (hasCoordDeg_const (1 - yCur)) (hasCoordDeg_eqPoly_r (Fin.snoc rCur 0))
  have hmain := hasCoordDeg_mul heq (hasCoordDeg_add_eq hnum hden)
  exact hasCoordDeg_add_eq hmain (zookMaskEvalFin_hasCoordDeg g polyOff 3)

theorem gkr2IntegrandZk_hypercubeSum {d : ℕ} (cN cD : (Fin (d + 1) → Bool) → Fp5Model)
    (g : Nat → Fp5Model) (childOff polyOff : Nat)
    (rCur : Fin d → Fp5Model) (yCur lam : Fp5Model) :
    (∑ b : Fin (d + 1) → Bool, gkr2IntegrandZk cN cD g childOff polyOff rCur yCur lam (fun i => bitF (b i))) =
    (1 - yCur) * (Multilinear.mleEval (gkrStep2Num cN cD) rCur +
      lam * Multilinear.mleEval (gkrStep2Den cD) rCur) +
    zookMaskHypercubeSum g polyOff (d + 1) 3 := by
  unfold gkr2IntegrandZk
  rw [Finset.sum_add_distrib, zookMaskEvalFin_hypercubeSum]
  congr 1
  let e : ((Fin d → Bool) × Bool) ≃ (Fin (d + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun b => (fun i => b i.castSucc, b (Fin.last d))
      left_inv := fun ⟨bHi, bm⟩ => Prod.ext
        (funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) bm bHi i)
        (Fin.snoc_last (α := fun _ => Bool) bm bHi)
      right_inv := fun b => funext fun i => Fin.lastCases (by simp) (fun j => by simp) i }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ u : Fin d → Bool,
      (∑ bm : Bool,
        (1 - yCur) * Multilinear.eqPoly (Fin.snoc rCur 0) (fun i => bitF (e (u, bm) i)) *
          gate2AryM
            ((1 - bitF (e (u, bm) (Fin.last d))) * Multilinear.mleEval (fun v => cN (Fin.cons false v)) (fun i => bitF (e (u, bm) i.castSucc)) + bitF (e (u, bm) (Fin.last d)) * g childOff)
            ((1 - bitF (e (u, bm) (Fin.last d))) * Multilinear.mleEval (fun v => cN (Fin.cons true v)) (fun i => bitF (e (u, bm) i.castSucc)) + bitF (e (u, bm) (Fin.last d)) * g (childOff + 1))
            ((1 - bitF (e (u, bm) (Fin.last d))) * Multilinear.mleEval (fun v => cD (Fin.cons false v)) (fun i => bitF (e (u, bm) i.castSucc)) + bitF (e (u, bm) (Fin.last d)) * g (childOff + 2))
            ((1 - bitF (e (u, bm) (Fin.last d))) * Multilinear.mleEval (fun v => cD (Fin.cons true v)) (fun i => bitF (e (u, bm) i.castSucc)) + bitF (e (u, bm) (Fin.last d)) * g (childOff + 3)) lam) =
      (1 - yCur) * gkr2IntegrandTrans cN cD rCur lam (fun i => bitF (u i)) := fun u => by
    rw [Fintype.sum_bool]
    have h1 : Multilinear.eqPoly (Fin.snoc rCur 0) (fun i => bitF (e (u, true) i)) = 0 := by
      rw [← oneSubLast_mul_eqPoly]; simp [e, Fin.snoc_last, bitF]
    have h0 : Multilinear.eqPoly (Fin.snoc rCur 0) (fun i => bitF (e (u, false) i)) =
        Multilinear.eqPoly rCur (fun i => bitF (u i)) := by
      rw [← oneSubLast_mul_eqPoly]; simp [e, Fin.snoc_last, Fin.snoc_castSucc, bitF]
    rw [h1, mul_zero, zero_mul, zero_add, h0]
    simp only [e, Equiv.coe_fn_mk, Fin.snoc_last, Fin.snoc_castSucc, bitF, Bool.false_eq_true,
      ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero, gkr2IntegrandTrans]
    ring
  simp_rw [hinner]
  rw [← Finset.mul_sum, gkr2IntegrandTrans_hypercubeSum]

/-- ZK `4`-ary GKR layer integrand (`HasCoordDeg 5`) over `x = (u, y) : Fin (d + 1) → Fp5Model`. -/
def gkr4IntegrandZk {d : ℕ} (cN cD : (Fin (d + 2) → Bool) → Fp5Model)
    (g : Nat → Fp5Model) (childOff polyOff : Nat)
    (rCur : Fin d → Fp5Model) (yCur lam : Fp5Model)
    (x : Fin (d + 1) → Fp5Model) : Fp5Model :=
  let u : Fin d → Fp5Model := fun i => x i.castSucc
  let y := x (Fin.last d)
  let bn0 := (1 - y) * Multilinear.mleEval (fun v => cN (cons2 false false v)) u + y * g childOff
  let bn1 := (1 - y) * Multilinear.mleEval (fun v => cN (cons2 true false v)) u + y * g (childOff + 1)
  let bn2 := (1 - y) * Multilinear.mleEval (fun v => cN (cons2 false true v)) u + y * g (childOff + 2)
  let bn3 := (1 - y) * Multilinear.mleEval (fun v => cN (cons2 true true v)) u + y * g (childOff + 3)
  let bd0 := (1 - y) * Multilinear.mleEval (fun v => cD (cons2 false false v)) u + y * g (childOff + 4)
  let bd1 := (1 - y) * Multilinear.mleEval (fun v => cD (cons2 true false v)) u + y * g (childOff + 5)
  let bd2 := (1 - y) * Multilinear.mleEval (fun v => cD (cons2 false true v)) u + y * g (childOff + 6)
  let bd3 := (1 - y) * Multilinear.mleEval (fun v => cD (cons2 true true v)) u + y * g (childOff + 7)
  (1 - yCur) * Multilinear.eqPoly (Fin.snoc rCur 0) x *
    gate4AryM bn0 bn1 bn2 bn3 bd0 bd1 bd2 bd3 lam +
  zookMaskEvalFin g polyOff 5 x

theorem gkr4IntegrandZk_hasCoordDeg {d : ℕ} (cN cD : (Fin (d + 2) → Bool) → Fp5Model)
    (g : Nat → Fp5Model) (childOff polyOff : Nat)
    (rCur : Fin d → Fp5Model) (yCur lam : Fp5Model) :
    HasCoordDeg 5 (gkr4IntegrandZk cN cD g childOff polyOff rCur yCur lam) := by
  unfold gkr4IntegrandZk gate4AryM
  have hn0 := hasCoordDeg_zkBlend1 (fun v => cN (cons2 false false v)) (g childOff)
  have hn1 := hasCoordDeg_zkBlend1 (fun v => cN (cons2 true false v)) (g (childOff + 1))
  have hn2 := hasCoordDeg_zkBlend1 (fun v => cN (cons2 false true v)) (g (childOff + 2))
  have hn3 := hasCoordDeg_zkBlend1 (fun v => cN (cons2 true true v)) (g (childOff + 3))
  have hd0 := hasCoordDeg_zkBlend1 (fun v => cD (cons2 false false v)) (g (childOff + 4))
  have hd1 := hasCoordDeg_zkBlend1 (fun v => cD (cons2 true false v)) (g (childOff + 5))
  have hd2 := hasCoordDeg_zkBlend1 (fun v => cD (cons2 false true v)) (g (childOff + 6))
  have hd3 := hasCoordDeg_zkBlend1 (fun v => cD (cons2 true true v)) (g (childOff + 7))
  have hd01 := hasCoordDeg_mul hd0 hd1
  have hd23 := hasCoordDeg_mul hd2 hd3
  have ha := hasCoordDeg_mul (hasCoordDeg_add_eq (hasCoordDeg_mul hn0 hd1) (hasCoordDeg_mul hn1 hd0)) hd23
  have hb := hasCoordDeg_mul (hasCoordDeg_add_eq (hasCoordDeg_mul hn2 hd3) (hasCoordDeg_mul hn3 hd2)) hd01
  have hden : HasCoordDeg 4 (fun x : Fin (d + 1) → Fp5Model => lam *
      ((((1 - x (Fin.last d)) * Multilinear.mleEval (fun v => cD (cons2 false false v)) (fun i => x i.castSucc) + x (Fin.last d) * g (childOff + 4)) *
        ((1 - x (Fin.last d)) * Multilinear.mleEval (fun v => cD (cons2 true false v)) (fun i => x i.castSucc) + x (Fin.last d) * g (childOff + 5))) *
       (((1 - x (Fin.last d)) * Multilinear.mleEval (fun v => cD (cons2 false true v)) (fun i => x i.castSucc) + x (Fin.last d) * g (childOff + 6)) *
        ((1 - x (Fin.last d)) * Multilinear.mleEval (fun v => cD (cons2 true true v)) (fun i => x i.castSucc) + x (Fin.last d) * g (childOff + 7))))) := by
    simpa using hasCoordDeg_mul (hasCoordDeg_const lam) (hasCoordDeg_mul hd01 hd23)
  have heq : HasCoordDeg 1 (fun x : Fin (d + 1) → Fp5Model =>
      (1 - yCur) * Multilinear.eqPoly (Fin.snoc rCur 0) x) := by
    simpa using hasCoordDeg_mul (hasCoordDeg_const (1 - yCur)) (hasCoordDeg_eqPoly_r (Fin.snoc rCur 0))
  have hmain := hasCoordDeg_mul heq (hasCoordDeg_add_eq (hasCoordDeg_add_eq ha hb) hden)
  exact hasCoordDeg_add_eq hmain (zookMaskEvalFin_hasCoordDeg g polyOff 5)

theorem gkr4IntegrandZk_hypercubeSum {d : ℕ} (cN cD : (Fin (d + 2) → Bool) → Fp5Model)
    (g : Nat → Fp5Model) (childOff polyOff : Nat)
    (rCur : Fin d → Fp5Model) (yCur lam : Fp5Model) :
    (∑ b : Fin (d + 1) → Bool, gkr4IntegrandZk cN cD g childOff polyOff rCur yCur lam (fun i => bitF (b i))) =
    (1 - yCur) * (Multilinear.mleEval (gkrStep4Num cN cD) rCur +
      lam * Multilinear.mleEval (gkrStep4Den cD) rCur) +
    zookMaskHypercubeSum g polyOff (d + 1) 5 := by
  unfold gkr4IntegrandZk
  rw [Finset.sum_add_distrib, zookMaskEvalFin_hypercubeSum]
  congr 1
  let e : ((Fin d → Bool) × Bool) ≃ (Fin (d + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun b => (fun i => b i.castSucc, b (Fin.last d))
      left_inv := fun ⟨bHi, bm⟩ => Prod.ext
        (funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) bm bHi i)
        (Fin.snoc_last (α := fun _ => Bool) bm bHi)
      right_inv := fun b => funext fun i => Fin.lastCases (by simp) (fun j => by simp) i }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ u : Fin d → Bool,
      (∑ bm : Bool,
        (1 - yCur) * Multilinear.eqPoly (Fin.snoc rCur 0) (fun i => bitF (e (u, bm) i)) *
          gate4AryM
            ((1 - bitF (e (u, bm) (Fin.last d))) * Multilinear.mleEval (fun v => cN (cons2 false false v)) (fun i => bitF (e (u, bm) i.castSucc)) + bitF (e (u, bm) (Fin.last d)) * g childOff)
            ((1 - bitF (e (u, bm) (Fin.last d))) * Multilinear.mleEval (fun v => cN (cons2 true false v)) (fun i => bitF (e (u, bm) i.castSucc)) + bitF (e (u, bm) (Fin.last d)) * g (childOff + 1))
            ((1 - bitF (e (u, bm) (Fin.last d))) * Multilinear.mleEval (fun v => cN (cons2 false true v)) (fun i => bitF (e (u, bm) i.castSucc)) + bitF (e (u, bm) (Fin.last d)) * g (childOff + 2))
            ((1 - bitF (e (u, bm) (Fin.last d))) * Multilinear.mleEval (fun v => cN (cons2 true true v)) (fun i => bitF (e (u, bm) i.castSucc)) + bitF (e (u, bm) (Fin.last d)) * g (childOff + 3))
            ((1 - bitF (e (u, bm) (Fin.last d))) * Multilinear.mleEval (fun v => cD (cons2 false false v)) (fun i => bitF (e (u, bm) i.castSucc)) + bitF (e (u, bm) (Fin.last d)) * g (childOff + 4))
            ((1 - bitF (e (u, bm) (Fin.last d))) * Multilinear.mleEval (fun v => cD (cons2 true false v)) (fun i => bitF (e (u, bm) i.castSucc)) + bitF (e (u, bm) (Fin.last d)) * g (childOff + 5))
            ((1 - bitF (e (u, bm) (Fin.last d))) * Multilinear.mleEval (fun v => cD (cons2 false true v)) (fun i => bitF (e (u, bm) i.castSucc)) + bitF (e (u, bm) (Fin.last d)) * g (childOff + 6))
            ((1 - bitF (e (u, bm) (Fin.last d))) * Multilinear.mleEval (fun v => cD (cons2 true true v)) (fun i => bitF (e (u, bm) i.castSucc)) + bitF (e (u, bm) (Fin.last d)) * g (childOff + 7)) lam) =
      (1 - yCur) * gkr4IntegrandTrans cN cD rCur lam (fun i => bitF (u i)) := fun u => by
    rw [Fintype.sum_bool]
    have h1 : Multilinear.eqPoly (Fin.snoc rCur 0) (fun i => bitF (e (u, true) i)) = 0 := by
      rw [← oneSubLast_mul_eqPoly]; simp [e, Fin.snoc_last, bitF]
    have h0 : Multilinear.eqPoly (Fin.snoc rCur 0) (fun i => bitF (e (u, false) i)) =
        Multilinear.eqPoly rCur (fun i => bitF (u i)) := by
      rw [← oneSubLast_mul_eqPoly]; simp [e, Fin.snoc_last, Fin.snoc_castSucc, bitF]
    rw [h1, mul_zero, zero_mul, zero_add, h0]
    simp only [e, Equiv.coe_fn_mk, Fin.snoc_last, Fin.snoc_castSucc, bitF, Bool.false_eq_true,
      ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero, gkr4IntegrandTrans]
    ring
  simp_rw [hinner]
  rw [← Finset.mul_sum, gkr4IntegrandTrans_hypercubeSum]

/-- **Single-Layer ZK Binary (`arity = 1, deg = 3`) GKR Extraction:** -/
theorem gkrLayer2_extract_zk {d : ℕ}
    (cN cD : (Fin (d + 1) → Bool) → Fp5Model)
    (g : Nat → Fp5Model) (childOff polyOff : Nat)
    {rCur uL : Fin d → Fp5Model}
    {yCur yNext vNum vDen rNumCur rDenCur lam offsetK gEval hn0 hn1 hd0 hd1 b0 : Fp5Model}
    {tr : Transcript Fp5Model[X] (fun _ => Fp5Model) (d + 1)}
    (hoff : offsetK = zookMaskHypercubeSum g polyOff (d + 1) 3 - yCur * (rNumCur + lam * rDenCur))
    (hgev : gEval = zookMaskEvalFin g polyOff 3 (Fin.snoc uL yNext))
    (hchk : scChecks 3 (vNum + lam * vDen + offsetK) tr)
    (hchals : scChals tr = List.ofFn (Fin.snoc uL yNext))
    (hclm : scClaim (vNum + lam * vDen + offsetK) tr =
      (1 - yCur) * (Multilinear.eqPoly rCur uL * (1 - yNext)) * gate2AryM hn0 hn1 hd0 hd1 lam + gEval)
    (hchildN : foldPairM b0 hn0 hn1 - yNext * ((1 - b0) * g childOff + b0 * g (childOff + 1)) =
      (1 - yNext) * Multilinear.mleEval cN (Fin.cons b0 uL))
    (hchildD : foldPairM b0 hd0 hd1 - yNext * ((1 - b0) * g (childOff + 2) + b0 * g (childOff + 3)) =
      (1 - yNext) * Multilinear.mleEval cD (Fin.cons b0 uL))
    (hnoLam : ¬ BadGkrLam (vNum - yCur * rNumCur) (vDen - yCur * rDenCur)
      ((1 - yCur) * Multilinear.mleEval (gkrStep2Num cN cD) rCur)
      ((1 - yCur) * Multilinear.mleEval (gkrStep2Den cD) rCur) lam)
    (hnoFlip : ¬ SumcheckHasFlip 3
      (partialHypercubeSum (gkr2IntegrandZk cN cD g childOff polyOff rCur yCur lam))
      (vNum + lam * vDen + offsetK) tr)
    (hnoFold : ¬ BadGkrFold2 hn0 hn1 hd0 hd1
      ((1 - yNext) * Multilinear.mleEval (fun v => cN (Fin.cons false v)) uL + yNext * g childOff)
      ((1 - yNext) * Multilinear.mleEval (fun v => cN (Fin.cons true v)) uL + yNext * g (childOff + 1))
      ((1 - yNext) * Multilinear.mleEval (fun v => cD (Fin.cons false v)) uL + yNext * g (childOff + 2))
      ((1 - yNext) * Multilinear.mleEval (fun v => cD (Fin.cons true v)) uL + yNext * g (childOff + 3)) b0) :
    vNum - yCur * rNumCur = (1 - yCur) * Multilinear.mleEval (gkrStep2Num cN cD) rCur ∧
    vDen - yCur * rDenCur = (1 - yCur) * Multilinear.mleEval (gkrStep2Den cD) rCur := by
  set tn0 := (1 - yNext) * Multilinear.mleEval (fun v => cN (Fin.cons false v)) uL + yNext * g childOff
  set tn1 := (1 - yNext) * Multilinear.mleEval (fun v => cN (Fin.cons true v)) uL + yNext * g (childOff + 1)
  set td0 := (1 - yNext) * Multilinear.mleEval (fun v => cD (Fin.cons false v)) uL + yNext * g (childOff + 2)
  set td1 := (1 - yNext) * Multilinear.mleEval (fun v => cD (Fin.cons true v)) uL + yNext * g (childOff + 3)
  rw [mleEval_cons] at hchildN hchildD
  have hfn : foldPairM b0 (hn0 - tn0) (hn1 - tn1) = 0 := by
    unfold foldPairM at hchildN ⊢; dsimp only [tn0, tn1]; linear_combination hchildN
  have hfd : foldPairM b0 (hd0 - td0) (hd1 - td1) = 0 := by
    unfold foldPairM at hchildD ⊢; dsimp only [td0, td1]; linear_combination hchildD
  have hnEq : hn0 = tn0 ∧ hn1 = tn1 := by
    by_contra hne; push Not at hne
    have hor : hn0 ≠ tn0 ∨ hn1 ≠ tn1 := by by_cases h0 : hn0 = tn0; exact Or.inr (hne h0); exact Or.inl h0
    exact hnoFold (Or.inl ⟨hor, hfn⟩)
  have hdEq : hd0 = td0 ∧ hd1 = td1 := by
    by_contra hne; push Not at hne
    have hor : hd0 ≠ td0 ∨ hd1 ≠ td1 := by by_cases h0 : hd0 = td0; exact Or.inr (hne h0); exact Or.inl h0
    exact hnoFold (Or.inr ⟨hor, hfd⟩)
  have hend : scClaim (vNum + lam * vDen + offsetK) tr =
      partialHypercubeSum (gkr2IntegrandZk cN cD g childOff polyOff rCur yCur lam) (scChals tr) := by
    rw [hchals, partialHypercubeSum_full, hclm, hgev, hnEq.1, hnEq.2, hdEq.1, hdEq.2]
    unfold gkr2IntegrandZk
    rw [← oneSubLast_mul_eqPoly]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    dsimp only [tn0, tn1, td0, td1]
    ring
  have hinit := sumcheck_no_flip_implies_initial_eq tr hchk hend hnoFlip
  rw [partialHypercubeSum_nil, gkr2IntegrandZk_hypercubeSum, hoff] at hinit
  have hlin : ((vNum - yCur * rNumCur) - (1 - yCur) * Multilinear.mleEval (gkrStep2Num cN cD) rCur) +
      lam * ((vDen - yCur * rDenCur) - (1 - yCur) * Multilinear.mleEval (gkrStep2Den cD) rCur) = 0 := by
    linear_combination hinit
  have hDeq : vDen - yCur * rDenCur = (1 - yCur) * Multilinear.mleEval (gkrStep2Den cD) rCur := by
    by_contra hne; exact hnoLam ⟨hne, hlin⟩
  have hNeq : vNum - yCur * rNumCur = (1 - yCur) * Multilinear.mleEval (gkrStep2Num cN cD) rCur := by
    rw [hDeq, sub_self, mul_zero, add_zero] at hlin; exact sub_eq_zero.mp hlin
  exact ⟨hNeq, hDeq⟩

/-- **Single-Layer ZK `4`-Ary (`arity = 2, deg = 5`) GKR Extraction:** -/
theorem gkrLayer4_extract_zk {d : ℕ}
    (cN cD : (Fin (d + 2) → Bool) → Fp5Model)
    (g : Nat → Fp5Model) (childOff polyOff : Nat)
    {rCur uL : Fin d → Fp5Model}
    {yCur yNext vNum vDen rNumCur rDenCur lam offsetK gEval
      hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3 b0 b1 : Fp5Model}
    {tr : Transcript Fp5Model[X] (fun _ => Fp5Model) (d + 1)}
    (hoff : offsetK = zookMaskHypercubeSum g polyOff (d + 1) 5 - yCur * (rNumCur + lam * rDenCur))
    (hgev : gEval = zookMaskEvalFin g polyOff 5 (Fin.snoc uL yNext))
    (hchk : scChecks 5 (vNum + lam * vDen + offsetK) tr)
    (hchals : scChals tr = List.ofFn (Fin.snoc uL yNext))
    (hclm : scClaim (vNum + lam * vDen + offsetK) tr =
      (1 - yCur) * (Multilinear.eqPoly rCur uL * (1 - yNext)) *
        gate4AryM hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3 lam + gEval)
    (hchildN : foldQuadM hn0 hn1 hn2 hn3 b0 b1 -
        yNext * (((1 - b0) * (1 - b1)) * g childOff + (b0 * (1 - b1)) * g (childOff + 1) +
                 ((1 - b0) * b1) * g (childOff + 2) + (b0 * b1) * g (childOff + 3)) =
      (1 - yNext) * Multilinear.mleEval cN (cons2 b0 b1 uL))
    (hchildD : foldQuadM hd0 hd1 hd2 hd3 b0 b1 -
        yNext * (((1 - b0) * (1 - b1)) * g (childOff + 4) + (b0 * (1 - b1)) * g (childOff + 5) +
                 ((1 - b0) * b1) * g (childOff + 6) + (b0 * b1) * g (childOff + 7)) =
      (1 - yNext) * Multilinear.mleEval cD (cons2 b0 b1 uL))
    (hnoLam : ¬ BadGkrLam (vNum - yCur * rNumCur) (vDen - yCur * rDenCur)
      ((1 - yCur) * Multilinear.mleEval (gkrStep4Num cN cD) rCur)
      ((1 - yCur) * Multilinear.mleEval (gkrStep4Den cD) rCur) lam)
    (hnoFlip : ¬ SumcheckHasFlip 5
      (partialHypercubeSum (gkr4IntegrandZk cN cD g childOff polyOff rCur yCur lam))
      (vNum + lam * vDen + offsetK) tr)
    (hnoFold : ¬ BadGkrFold4 hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3
      ((1 - yNext) * Multilinear.mleEval (fun v => cN (cons2 false false v)) uL + yNext * g childOff)
      ((1 - yNext) * Multilinear.mleEval (fun v => cN (cons2 true false v)) uL + yNext * g (childOff + 1))
      ((1 - yNext) * Multilinear.mleEval (fun v => cN (cons2 false true v)) uL + yNext * g (childOff + 2))
      ((1 - yNext) * Multilinear.mleEval (fun v => cN (cons2 true true v)) uL + yNext * g (childOff + 3))
      ((1 - yNext) * Multilinear.mleEval (fun v => cD (cons2 false false v)) uL + yNext * g (childOff + 4))
      ((1 - yNext) * Multilinear.mleEval (fun v => cD (cons2 true false v)) uL + yNext * g (childOff + 5))
      ((1 - yNext) * Multilinear.mleEval (fun v => cD (cons2 false true v)) uL + yNext * g (childOff + 6))
      ((1 - yNext) * Multilinear.mleEval (fun v => cD (cons2 true true v)) uL + yNext * g (childOff + 7))
      (fun i : Fin 2 => if i.val = 0 then b0 else b1)) :
    vNum - yCur * rNumCur = (1 - yCur) * Multilinear.mleEval (gkrStep4Num cN cD) rCur ∧
    vDen - yCur * rDenCur = (1 - yCur) * Multilinear.mleEval (gkrStep4Den cD) rCur := by
  set tn0 := (1 - yNext) * Multilinear.mleEval (fun v => cN (cons2 false false v)) uL + yNext * g childOff
  set tn1 := (1 - yNext) * Multilinear.mleEval (fun v => cN (cons2 true false v)) uL + yNext * g (childOff + 1)
  set tn2 := (1 - yNext) * Multilinear.mleEval (fun v => cN (cons2 false true v)) uL + yNext * g (childOff + 2)
  set tn3 := (1 - yNext) * Multilinear.mleEval (fun v => cN (cons2 true true v)) uL + yNext * g (childOff + 3)
  set td0 := (1 - yNext) * Multilinear.mleEval (fun v => cD (cons2 false false v)) uL + yNext * g (childOff + 4)
  set td1 := (1 - yNext) * Multilinear.mleEval (fun v => cD (cons2 true false v)) uL + yNext * g (childOff + 5)
  set td2 := (1 - yNext) * Multilinear.mleEval (fun v => cD (cons2 false true v)) uL + yNext * g (childOff + 6)
  set td3 := (1 - yNext) * Multilinear.mleEval (fun v => cD (cons2 true true v)) uL + yNext * g (childOff + 7)
  rw [mleEval_cons2] at hchildN hchildD
  have hfn : foldQuadM (hn0 - tn0) (hn1 - tn1) (hn2 - tn2) (hn3 - tn3) b0 b1 = 0 := by
    unfold foldQuadM at hchildN ⊢; dsimp only [tn0, tn1, tn2, tn3]; linear_combination hchildN
  have hfd : foldQuadM (hd0 - td0) (hd1 - td1) (hd2 - td2) (hd3 - td3) b0 b1 = 0 := by
    unfold foldQuadM at hchildD ⊢; dsimp only [td0, td1, td2, td3]; linear_combination hchildD
  have hnEq : hn0 = tn0 ∧ hn1 = tn1 ∧ hn2 = tn2 ∧ hn3 = tn3 := by
    by_contra hne
    have hor : hn0 ≠ tn0 ∨ hn1 ≠ tn1 ∨ hn2 ≠ tn2 ∨ hn3 ≠ tn3 := by tauto
    exact hnoFold (Or.inl ⟨hor, by simpa using hfn⟩)
  have hdEq : hd0 = td0 ∧ hd1 = td1 ∧ hd2 = td2 ∧ hd3 = td3 := by
    by_contra hne
    have hor : hd0 ≠ td0 ∨ hd1 ≠ td1 ∨ hd2 ≠ td2 ∨ hd3 ≠ td3 := by tauto
    exact hnoFold (Or.inr ⟨hor, by simpa using hfd⟩)
  have hend : scClaim (vNum + lam * vDen + offsetK) tr =
      partialHypercubeSum (gkr4IntegrandZk cN cD g childOff polyOff rCur yCur lam) (scChals tr) := by
    rw [hchals, partialHypercubeSum_full, hclm, hgev,
        hnEq.1, hnEq.2.1, hnEq.2.2.1, hnEq.2.2.2,
        hdEq.1, hdEq.2.1, hdEq.2.2.1, hdEq.2.2.2]
    unfold gkr4IntegrandZk
    rw [← oneSubLast_mul_eqPoly]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    dsimp only [tn0, tn1, tn2, tn3, td0, td1, td2, td3]
    ring
  have hinit := sumcheck_no_flip_implies_initial_eq tr hchk hend hnoFlip
  rw [partialHypercubeSum_nil, gkr4IntegrandZk_hypercubeSum, hoff] at hinit
  have hlin : ((vNum - yCur * rNumCur) - (1 - yCur) * Multilinear.mleEval (gkrStep4Num cN cD) rCur) +
      lam * ((vDen - yCur * rDenCur) - (1 - yCur) * Multilinear.mleEval (gkrStep4Den cD) rCur) = 0 := by
    linear_combination hinit
  have hDeq : vDen - yCur * rDenCur = (1 - yCur) * Multilinear.mleEval (gkrStep4Den cD) rCur := by
    by_contra hne; exact hnoLam ⟨hne, hlin⟩
  have hNeq : vNum - yCur * rNumCur = (1 - yCur) * Multilinear.mleEval (gkrStep4Num cN cD) rCur := by
    rw [hDeq, sub_self, mul_zero, add_zero] at hlin; exact sub_eq_zero.mp hlin
  exact ⟨hNeq, hDeq⟩

/-- Per-round `RbrSound` bounds (`3/p^5` for binary, `5/p^5` for `4`-ary) for ZK GKR layers. -/
theorem gkr2Zk_rbr_bound {d : ℕ} (cN cD : (Fin (d + 1) → Bool) → Fp5Model)
    (g : Nat → Fp5Model) (childOff polyOff : Nat)
    (rCur : Fin d → Fp5Model) (yCur vNum vDen lam offsetK : Fp5Model) :
    RbrSound (d + 1) (sumcheckDoomed 3 (vNum + lam * vDen + offsetK)
      (partialHypercubeSum (gkr2IntegrandZk cN cD g childOff polyOff rCur yCur lam)))
      (fun _ => (3 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  obtain ⟨_, hspec⟩ := sumcheckSpec_of_coordDeg
    (gkr2IntegrandZk_hasCoordDeg cN cD g childOff polyOff rCur yCur lam)
  exact hop4_gkr_layer_rbr_sound hspec _

theorem gkr4Zk_rbr_bound {d : ℕ} (cN cD : (Fin (d + 2) → Bool) → Fp5Model)
    (g : Nat → Fp5Model) (childOff polyOff : Nat)
    (rCur : Fin d → Fp5Model) (yCur vNum vDen lam offsetK : Fp5Model) :
    RbrSound (d + 1) (sumcheckDoomed 5 (vNum + lam * vDen + offsetK)
      (partialHypercubeSum (gkr4IntegrandZk cN cD g childOff polyOff rCur yCur lam)))
      (fun _ => (5 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  obtain ⟨_, hspec⟩ := sumcheckSpec_of_coordDeg
    (gkr4IntegrandZk_hasCoordDeg cN cD g childOff polyOff rCur yCur lam)
  exact hop4_gkr_layer_rbr_sound hspec _

/-! ## 5. Executable Unpacking & Multi-Layer Inductive Extraction (Transparent & ZK) -/

private theorem arrayToFinExt5_cons1 {d : ℕ} (b0 : GoldilocksExt5) (u : Array GoldilocksExt5)
    (hu : u.size = d) :
    Qrom.arrayToFinExt5 (d + 1) (#[b0] ++ u) = Fin.cons b0.toModel (Qrom.arrayToFinExt5 d u) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · unfold Qrom.arrayToFinExt5
    simp only [Fin.val_zero, Fin.cons_zero]
    have hlt : 0 < (#[b0] ++ u).size := by simp
    rw [getElem!_pos (#[b0] ++ u) 0 hlt, Array.getElem_append_left (by simp)]
    rfl
  · intro j
    unfold Qrom.arrayToFinExt5
    simp only [Fin.val_succ, Fin.cons_succ]
    have hlt : j.val + 1 < (#[b0] ++ u).size := by simp [hu]; omega
    rw [getElem!_pos (#[b0] ++ u) (j.val + 1) hlt, Array.getElem_append_right (by simp)]
    have hsub : j.val + 1 - #[b0].size = j.val := by simp
    simp only [hsub]
    rw [← getElem!_pos u j.val (by omega)]

private theorem arrayToFinExt5_cons2 {d : ℕ} (b0 b1 : GoldilocksExt5) (u : Array GoldilocksExt5)
    (hu : u.size = d) :
    Qrom.arrayToFinExt5 (d + 2) (#[b0, b1] ++ u) =
      cons2 b0.toModel b1.toModel (Qrom.arrayToFinExt5 d u) := by
  funext i
  refine Fin.cases ?_ (fun i1 => Fin.cases ?_ ?_ i1) i
  · unfold Qrom.arrayToFinExt5 cons2
    simp only [Fin.val_zero, Fin.cons_zero]
    have hlt : 0 < (#[b0, b1] ++ u).size := by simp
    rw [getElem!_pos (#[b0, b1] ++ u) 0 hlt, Array.getElem_append_left (by simp)]
    rfl
  · unfold Qrom.arrayToFinExt5 cons2
    simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Fin.cons_succ, Fin.cons_zero]
    have hlt : 1 < (#[b0, b1] ++ u).size := by simp; omega
    rw [getElem!_pos (#[b0, b1] ++ u) 1 hlt, Array.getElem_append_left (by simp)]
    rfl
  · intro j
    unfold Qrom.arrayToFinExt5 cons2
    simp only [Fin.val_succ, Fin.cons_succ]
    have hlt : j.val + 1 + 1 < (#[b0, b1] ++ u).size := by simp [hu]; omega
    rw [getElem!_pos (#[b0, b1] ++ u) (j.val + 1 + 1) hlt, Array.getElem_append_right (by simp)]
    have hsub : j.val + 1 + 1 - #[b0, b1].size = j.val := by simp
    simp only [hsub]
    rw [← getElem!_pos u j.val (by omega)]

private theorem array_map_toList_ofFn' {n : ℕ} (arr : Array GoldilocksExt5) (hsz : arr.size = n) :
    ((arr.extract 0 arr.size).map GoldilocksExt5.toModel).toList =
    List.ofFn (Qrom.arrayToFinExt5 n arr) := by
  have hex : arr.extract 0 arr.size = arr := Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, le_rfl⟩)
  rw [hex]
  refine List.ext_getElem (by simp [hsz]) fun i hi1 _ => ?_
  simp only [Array.toList_map, List.getElem_map, List.getElem_ofFn, Qrom.arrayToFinExt5]
  have hlt : i < arr.size := by simp only [Array.length_toList, Array.size_map] at hi1; exact hi1
  rw [getElem!_pos arr i hlt]
  rfl

private theorem list_ofFn_snoc' {n : ℕ} {α : Type*} (f : Fin n → α) (x : α) :
    List.ofFn f ++ [x] = List.ofFn (Fin.snoc f x) := by
  rw [List.ofFn_succ', List.concat_eq_append, Fin.snoc_last]
  simp only [Fin.snoc_castSucc]

private theorem eqEval_refines_gkr {d : ℕ} {rCur uL : Array GoldilocksExt5} {eqV : GoldilocksExt5}
    (hr : rCur.size = d) (hu : uL.size = d)
    (heq : (if d == 0 then some GoldilocksExt5.one else eqEval rCur uL) = some eqV) :
    eqV.toModel = Multilinear.eqPoly (Qrom.arrayToFinExt5 d rCur) (Qrom.arrayToFinExt5 d uL) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at heq
    subst heq
    rw [ext5_toModel_one]; unfold Multilinear.eqPoly; simp
  · have hbeq : (d == 0) = false := beq_false_of_ne hd0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at heq
    obtain ⟨_, hv⟩ := eqEval_refines heq
    subst hr
    rw [hv]
    congr 1
    · funext i; unfold Qrom.arrayToFinExt5; rw [getElem!_pos rCur i.val i.isLt]
    · funext i; unfold Qrom.arrayToFinExt5; rw [getElem!_pos uL i.val (by omega)]

private theorem option_ite_bind_eq_some {α β : Type} (c : Bool) (a b : Option α)
    (f : α → Option β) (y : β)
    (h : (if c = true then a >>= f else b >>= f) = some y) :
    ∃ x : α, (if c = true then a else b) = some x ∧ f x = some y := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hb : b with
    | none => rw [hb] at h; cases h
    | some x => rw [hb] at h; exact ⟨x, rfl, h⟩
  · simp only [↓reduceIte] at h ⊢
    cases ha : a with
    | none => rw [ha] at h; cases h
    | some x => rw [ha] at h; exact ⟨x, rfl, h⟩

private theorem size_mkEmpty_gkr {α : Type*} (n : ℕ) : (Array.mkEmpty (α := α) n).size = 0 := rfl

private theorem gkrPushExt5_size (n : ℕ) {c0 c1 : TwoCursor} {a0 a1 : Array GoldilocksExt5}
    (h : forIn (m := Option) [0:n] (c0, a0)
        (fun _ st => do let (c', v) ← st.1.readFrontExt5; pure (ForInStep.yield (c', st.2.push v))) =
      some (c1, a1)) :
    a1.size = a0.size + n := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  have hr : List.range' [0:n].start [0:n].size [0:n].step = List.range n := by
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range_eq_range']
  rw [hr] at h
  have hgo : ∀ (l : List ℕ) (x0 x1 : TwoCursor) (b0 b1 : Array GoldilocksExt5),
      forIn (m := Option) l (x0, b0)
        (fun _ st => do let (c', v) ← st.1.readFrontExt5; pure (ForInStep.yield (c', st.2.push v))) =
      some (x1, b1) → b1.size = b0.size + l.length := by
    intro l
    induction l with
    | nil =>
      intro x0 x1 b0 b1 hl
      simp only [List.forIn_nil, pure, Option.some.injEq, Prod.mk.injEq] at hl
      rw [hl.2]; simp
    | cons _ rest ih =>
      intro x0 x1 b0 b1 hl
      rw [List.forIn_cons] at hl
      rcases Option.bind_eq_some_iff.mp hl with ⟨step, hstep, hrest⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c', v⟩, _, hsome⟩
      injection hsome with hs; subst hs
      have hih := ih c' x1 (b0.push v) b1 hrest
      simp only [Array.size_push, List.length_cons] at hih ⊢; omega
  have hres := hgo (List.range n) c0 c1 a0 a1 h
  rwa [List.length_range] at hres

/-! ### Transparent GKR Unpacked Layer Witness & Inductive Extraction -/

/-- Unpacked single-layer witness from one step of `verifyGkrLogupTransparentWith` (zero-index inductive). -/
inductive GkrTransStepWitness (d : ℕ) (rCur : Array GoldilocksExt5) (vNum vDen : GoldilocksExt5)
    (spec : GkrLayerSpec) (rNext : Array GoldilocksExt5) (vNumNext vDenNext : GoldilocksExt5) : Type where
  | bin (hbit : spec.bitDepth = d) (har : spec.arity = 1) (hdeg : spec.deg = 3)
      (lam : GoldilocksExt5) (uL : Array GoldilocksExt5) (huL : uL.size = d)
      (tr : Transcript Fp5Model[X] (fun _ => Fp5Model) d)
      (n0 n1 d0 d1 b0 : GoldilocksExt5)
      (hchk : scChecks 3 (vNum.toModel + lam.toModel * vDen.toModel) tr)
      (hchals : scChals tr = List.ofFn (Qrom.arrayToFinExt5 d uL))
      (hclm : scClaim (vNum.toModel + lam.toModel * vDen.toModel) tr =
        Multilinear.eqPoly (Qrom.arrayToFinExt5 d rCur) (Qrom.arrayToFinExt5 d uL) *
          gate2AryM n0.toModel n1.toModel d0.toModel d1.toModel lam.toModel)
      (hrNext : rNext = #[b0] ++ uL)
      (hvNumNext : vNumNext = Cryptix.CertiWHIR.foldPair b0 n0 n1)
      (hvDenNext : vDenNext = Cryptix.CertiWHIR.foldPair b0 d0 d1)
  | quad (hbit : spec.bitDepth = d) (har : spec.arity = 2) (hdeg : spec.deg = 5)
      (lam : GoldilocksExt5) (uL : Array GoldilocksExt5) (huL : uL.size = d)
      (tr : Transcript Fp5Model[X] (fun _ => Fp5Model) d)
      (n0 n1 n2 n3 d0 d1 d2 d3 b0 b1 : GoldilocksExt5)
      (hchk : scChecks 5 (vNum.toModel + lam.toModel * vDen.toModel) tr)
      (hchals : scChals tr = List.ofFn (Qrom.arrayToFinExt5 d uL))
      (hclm : scClaim (vNum.toModel + lam.toModel * vDen.toModel) tr =
        Multilinear.eqPoly (Qrom.arrayToFinExt5 d rCur) (Qrom.arrayToFinExt5 d uL) *
          gate4AryM n0.toModel n1.toModel n2.toModel n3.toModel
            d0.toModel d1.toModel d2.toModel d3.toModel lam.toModel)
      (hrNext : rNext = #[b0, b1] ++ uL)
      (hvNumNext : vNumNext = foldQuad n0 n1 n2 n3 b0 b1)
      (hvDenNext : vDenNext = foldQuad d0 d1 d2 d3 b0 b1)

/-- Full unpacked chain of transparent GKR layer witnesses along `ls : List GkrLayerSpec`
(structural recursion on `ls` — zero dependent-index overhead!). -/
def GkrTransChain :
    (d : ℕ) → (ls : List GkrLayerSpec) →
    Array GoldilocksExt5 → GoldilocksExt5 → GoldilocksExt5 →
    Array GoldilocksExt5 → GoldilocksExt5 → GoldilocksExt5 → Type
  | d, [], r0, vN0, vD0, rEnd, vNEnd, vDEnd =>
    PLift (r0.size = d ∧ rEnd = r0 ∧ vNEnd = vN0 ∧ vDEnd = vD0)
  | d, spec :: rest, r0, vN0, vD0, rEnd, vNEnd, vDEnd =>
    Σ' (rMid : Array GoldilocksExt5) (vNMid vDMid : GoldilocksExt5),
      PLift (r0.size = d) ×
      GkrTransStepWitness d r0 vN0 vD0 spec rMid vNMid vDMid ×
      GkrTransChain (d + spec.arity) rest rMid vNMid vDMid rEnd vNEnd vDEnd

/-- Combined bad event along an unpacked Transparent GKR chain (disjunction over all layers of
`BadGkrLam ∨ SumcheckHasFlip ∨ BadGkrFold`). -/
def BadGkrTransChain :
    {d : ℕ} → {ls : List GkrLayerSpec} →
    {r0 rEnd : Array GoldilocksExt5} → {vN0 vD0 vNEnd vDEnd : GoldilocksExt5} →
    GkrTransChain d ls r0 vN0 vD0 rEnd vNEnd vDEnd →
    ((Fin (d + gkrSpecsAritySum ls) → Bool) → Fp5Model) →
    ((Fin (d + gkrSpecsAritySum ls) → Bool) → Fp5Model) → Prop
  | _, [], _, _, _, _, _, _, _, _, _ => False
  | d, spec :: rest, r0, _, vN0, vD0, _, _, ⟨_, _, _, _, step, tail⟩, leafN, leafD =>
    let hEq : (d + spec.arity) + gkrSpecsAritySum rest = d + gkrSpecsAritySum (spec :: rest) := by
      simp [gkrSpecsAritySum]; omega
    let leafN' := castCube hEq leafN
    let leafD' := castCube hEq leafD
    let (cN, cD) := gkrFoldList (d + spec.arity) rest leafN' leafD'
    BadGkrTransChain tail leafN' leafD' ∨
    match step with
    | .bin _ har _ lam uL _ tr n0 n1 d0 d1 b0 _ _ _ _ _ _ =>
      let cN1 : (Fin (d + 1) → Bool) → Fp5Model := castCube (by omega) cN
      let cD1 : (Fin (d + 1) → Bool) → Fp5Model := castCube (by omega) cD
      let rCurM := Qrom.arrayToFinExt5 d r0
      let uLM := Qrom.arrayToFinExt5 d uL
      BadGkrLam vN0.toModel vD0.toModel (Multilinear.mleEval (gkrStep2Num cN1 cD1) rCurM)
        (Multilinear.mleEval (gkrStep2Den cD1) rCurM) lam.toModel ∨
      SumcheckHasFlip 3 (partialHypercubeSum (gkr2IntegrandTrans cN1 cD1 rCurM lam.toModel))
        (vN0.toModel + lam.toModel * vD0.toModel) tr ∨
      BadGkrFold2 n0.toModel n1.toModel d0.toModel d1.toModel
        (Multilinear.mleEval (fun v => cN1 (Fin.cons false v)) uLM)
        (Multilinear.mleEval (fun v => cN1 (Fin.cons true v)) uLM)
        (Multilinear.mleEval (fun v => cD1 (Fin.cons false v)) uLM)
        (Multilinear.mleEval (fun v => cD1 (Fin.cons true v)) uLM) b0.toModel
    | .quad _ har _ lam uL _ tr n0 n1 n2 n3 d0 d1 d2 d3 b0 b1 _ _ _ _ _ _ =>
      let cN2 : (Fin (d + 2) → Bool) → Fp5Model := castCube (by omega) cN
      let cD2 : (Fin (d + 2) → Bool) → Fp5Model := castCube (by omega) cD
      let rCurM := Qrom.arrayToFinExt5 d r0
      let uLM := Qrom.arrayToFinExt5 d uL
      BadGkrLam vN0.toModel vD0.toModel (Multilinear.mleEval (gkrStep4Num cN2 cD2) rCurM)
        (Multilinear.mleEval (gkrStep4Den cD2) rCurM) lam.toModel ∨
      SumcheckHasFlip 5 (partialHypercubeSum (gkr4IntegrandTrans cN2 cD2 rCurM lam.toModel))
        (vN0.toModel + lam.toModel * vD0.toModel) tr ∨
      BadGkrFold4 n0.toModel n1.toModel n2.toModel n3.toModel
        d0.toModel d1.toModel d2.toModel d3.toModel
        (Multilinear.mleEval (fun v => cN2 (cons2 false false v)) uLM)
        (Multilinear.mleEval (fun v => cN2 (cons2 true false v)) uLM)
        (Multilinear.mleEval (fun v => cN2 (cons2 false true v)) uLM)
        (Multilinear.mleEval (fun v => cN2 (cons2 true true v)) uLM)
        (Multilinear.mleEval (fun v => cD2 (cons2 false false v)) uLM)
        (Multilinear.mleEval (fun v => cD2 (cons2 true false v)) uLM)
        (Multilinear.mleEval (fun v => cD2 (cons2 false true v)) uLM)
        (Multilinear.mleEval (fun v => cD2 (cons2 true true v)) uLM)
        (fun i : Fin 2 => if i.val = 0 then b0.toModel else b1.toModel)

/-- **Bottom-Up Inductive Extraction Along Any Transparent GKR Chain:** -/
theorem gkrTransChain_extract {d : ℕ} {ls : List GkrLayerSpec}
    {r0 rEnd : Array GoldilocksExt5} {vN0 vD0 vNEnd vDEnd : GoldilocksExt5}
    (chain : GkrTransChain d ls r0 vN0 vD0 rEnd vNEnd vDEnd)
    (leafN leafD : (Fin (d + gkrSpecsAritySum ls) → Bool) → Fp5Model)
    (hleafN : vNEnd.toModel = Multilinear.mleEval leafN (Qrom.arrayToFinExt5 (d + gkrSpecsAritySum ls) rEnd))
    (hleafD : vDEnd.toModel = Multilinear.mleEval leafD (Qrom.arrayToFinExt5 (d + gkrSpecsAritySum ls) rEnd))
    (hgood : ¬ BadGkrTransChain chain leafN leafD) :
    vN0.toModel = Multilinear.mleEval (gkrFoldList d ls leafN leafD).1 (Qrom.arrayToFinExt5 d r0) ∧
    vD0.toModel = Multilinear.mleEval (gkrFoldList d ls leafN leafD).2 (Qrom.arrayToFinExt5 d r0) := by
  induction ls generalizing d r0 vN0 vD0 with
  | nil =>
    rcases chain with ⟨_, rfl, rfl, rfl⟩
    simp only [gkrFoldList]
    rw [hleafN, hleafD, castCube_mleEval, castCube_mleEval]
    exact ⟨by congr 1, by congr 1⟩
  | cons spec rest ih =>
    rcases chain with ⟨rMid, vNMid, vDMid, ⟨hr0⟩, step, tail⟩
    have hEq : (d + spec.arity) + gkrSpecsAritySum rest = d + gkrSpecsAritySum (spec :: rest) := by
      simp [gkrSpecsAritySum]; omega
    let leafN' := castCube hEq leafN
    let leafD' := castCube hEq leafD
    have hleafN' : vNEnd.toModel =
        Multilinear.mleEval leafN' (Qrom.arrayToFinExt5 ((d + spec.arity) + gkrSpecsAritySum rest) rEnd) := by
      rw [hleafN, castCube_mleEval]; congr 1
    have hleafD' : vDEnd.toModel =
        Multilinear.mleEval leafD' (Qrom.arrayToFinExt5 ((d + spec.arity) + gkrSpecsAritySum rest) rEnd) := by
      rw [hleafD, castCube_mleEval]; congr 1
    have hnotTail : ¬ BadGkrTransChain tail leafN' leafD' := fun h => hgood (Or.inl h)
    obtain ⟨hmidN, hmidD⟩ := ih tail leafN' leafD' hleafN' hleafD' hnotTail
    cases step with
    | bin hbit har hdeg lam uL huL tr n0 n1 d0 d1 b0 hchk hchals hclm hrNext hvN hvD =>
      have hnotStep : ¬ (BadGkrLam _ _ _ _ _ ∨ _ ∨ _) := fun h => hgood (Or.inr h)
      have hnoLam : ¬ BadGkrLam _ _ _ _ _ := fun h => hnotStep (Or.inl h)
      have hnoFlip : ¬ SumcheckHasFlip 3 _ _ tr := fun h => hnotStep (Or.inr (Or.inl h))
      have hnoFold : ¬ BadGkrFold2 _ _ _ _ _ _ _ _ _ := fun h => hnotStep (Or.inr (Or.inr h))
      have hcN : foldPairM b0.toModel n0.toModel n1.toModel =
          Multilinear.mleEval (castCube (by omega : d + 1 = d + spec.arity)
            (gkrFoldList (d + spec.arity) rest leafN' leafD').1)
            (Fin.cons b0.toModel (Qrom.arrayToFinExt5 d uL)) := by
        rw [← foldPair_toModel, ← hvN, hmidN, hrNext, castCube_mleEval]
        congr 1; rw [← arrayToFinExt5_cons1 b0 uL huL]; funext i; rfl
      have hcD : foldPairM b0.toModel d0.toModel d1.toModel =
          Multilinear.mleEval (castCube (by omega : d + 1 = d + spec.arity)
            (gkrFoldList (d + spec.arity) rest leafN' leafD').2)
            (Fin.cons b0.toModel (Qrom.arrayToFinExt5 d uL)) := by
        rw [← foldPair_toModel, ← hvD, hmidD, hrNext, castCube_mleEval]
        congr 1; rw [← arrayToFinExt5_cons1 b0 uL huL]; funext i; rfl
      obtain ⟨hN, hD⟩ := gkrLayer2_extract_trans _ _ hchk hchals hclm hcN hcD hnoLam hnoFlip hnoFold
      simp only [gkrFoldList, har, ↓reduceDIte]
      exact ⟨hN, hD⟩
    | quad hbit har hdeg lam uL huL tr n0 n1 n2 n3 d0 d1 d2 d3 b0 b1 hchk hchals hclm hrNext hvN hvD =>
      have hnotStep : ¬ (BadGkrLam _ _ _ _ _ ∨ _ ∨ _) := fun h => hgood (Or.inr h)
      have hnoLam : ¬ BadGkrLam _ _ _ _ _ := fun h => hnotStep (Or.inl h)
      have hnoFlip : ¬ SumcheckHasFlip 5 _ _ tr := fun h => hnotStep (Or.inr (Or.inl h))
      have hnoFold : ¬ BadGkrFold4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := fun h => hnotStep (Or.inr (Or.inr h))
      have hcN : foldQuadM n0.toModel n1.toModel n2.toModel n3.toModel b0.toModel b1.toModel =
          Multilinear.mleEval (castCube (by omega : d + 2 = d + spec.arity)
            (gkrFoldList (d + spec.arity) rest leafN' leafD').1)
            (cons2 b0.toModel b1.toModel (Qrom.arrayToFinExt5 d uL)) := by
        rw [← foldQuad_toModel, ← hvN, hmidN, hrNext, castCube_mleEval]
        congr 1; rw [← arrayToFinExt5_cons2 b0 b1 uL huL]; funext i; rfl
      have hcD : foldQuadM d0.toModel d1.toModel d2.toModel d3.toModel b0.toModel b1.toModel =
          Multilinear.mleEval (castCube (by omega : d + 2 = d + spec.arity)
            (gkrFoldList (d + spec.arity) rest leafN' leafD').2)
            (cons2 b0.toModel b1.toModel (Qrom.arrayToFinExt5 d uL)) := by
        rw [← foldQuad_toModel, ← hvD, hmidD, hrNext, castCube_mleEval]
        congr 1; rw [← arrayToFinExt5_cons2 b0 b1 uL huL]; funext i; rfl
      obtain ⟨hN, hD⟩ := gkrLayer4_extract_trans _ _ hchk hchals hclm hcN hcD hnoLam hnoFlip hnoFold
      have h21 : ¬ (2 = 1) := by decide
      simp only [gkrFoldList, har, h21, ↓reduceDIte]
      exact ⟨hN, hD⟩

/-- **Executable Unpacking of `verifyGkrLogupTransparentWith`:** -/
theorem verifyGkrLogupTransparentWith_unpack (H : WhirHashOracle) (lGkr : ℕ)
    (pubRat : GoldilocksExt5) (cur curEnd : TwoCursor) (ch chEnd : V7Challenger)
    (rLu : Array GoldilocksExt5) (vNum vDen : GoldilocksExt5)
    (h : verifyGkrLogupTransparentWith H lGkr pubRat cur ch = some (curEnd, chEnd, rLu, vNum, vDen)) :
    ∃ den0 : GoldilocksExt5,
      den0 ≠ GoldilocksExt5.zero ∧
      rLu.size = lGkr ∧
      Nonempty (GkrTransChain 0 (gkrLayerSchedule lGkr).toList
        #[] (pubRat.mul den0) den0 rLu vNum vDen) := by
  unfold verifyGkrLogupTransparentWith at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur1, den0⟩, _, h⟩
  by_cases hden0 : den0 == GoldilocksExt5.zero
  · simp only [hden0, ↓reduceIte] at h; cases h
  simp only [hden0, Bool.false_eq_true, ↓reduceIte] at h
  have hdenNe : den0 ≠ GoldilocksExt5.zero := by simpa [beq_iff_eq] using hden0
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cF, tF, rF, vNF, vDF⟩, hloop, hret⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hret
  rcases hret with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [← Array.forIn_toList] at hloop
  -- Prove loop unpacking by induction on ANY valid list `ls`
  have hgo : ∀ (ls : List GkrLayerSpec) (d : ℕ)
      (c0 c1 : TwoCursor) (t0 t1 : V7Challenger)
      (r0 r1 : Array GoldilocksExt5) (vN0 vD0 vN1 vD1 : GoldilocksExt5),
      GkrSpecsValid d ls → r0.size = d →
      forIn (m := Option) ls (c0, t0, r0, vN0, vD0) (fun spec st => do
        let (t1', lam) ← sampleChallengeExt5With H st.2.1
        let mut c := st.1
        let mut t := t1'
        let mut claim := st.2.2.2.1.add (lam.mul st.2.2.2.2)
        let mut uL := Array.mkEmpty spec.bitDepth
        for _ in [0:spec.bitDepth] do
          let (c', t', alpha, nextClaim) ← recvSumcheckPolyWith H spec.deg claim c t
          c := c'; t := t'; claim := nextClaim; uL := uL.push alpha
        let eqV ← if spec.bitDepth == 0 then some GoldilocksExt5.one else eqEval st.2.2.1 uL
        if spec.arity == 1 then
          let mut quad := Array.mkEmpty 4
          for _ in [0:4] do
            let (c', v) ← c.readFrontExt5; c := c'; quad := quad.push v
          t := observeExt5SliceWith H t quad
          let (n0, n1, d0, d1) := (quad[0]!, quad[1]!, quad[2]!, quad[3]!)
          let expected := eqV.mul (gate2Ary n0 n1 d0 d1 lam)
          if expected != claim then failure
          let (t2, b0) ← sampleChallengeExt5With H t
          pure (ForInStep.yield (c, t2, #[b0] ++ uL,
            Cryptix.CertiWHIR.foldPair b0 n0 n1, Cryptix.CertiWHIR.foldPair b0 d0 d1))
        else
          let mut oct := Array.mkEmpty 8
          for _ in [0:8] do
            let (c', v) ← c.readFrontExt5; c := c'; oct := oct.push v
          t := observeExt5SliceWith H t oct
          let (n0, n1, n2, n3) := (oct[0]!, oct[1]!, oct[2]!, oct[3]!)
          let (d0, d1, d2, d3) := (oct[4]!, oct[5]!, oct[6]!, oct[7]!)
          let expected := eqV.mul (gate4Ary n0 n1 n2 n3 d0 d1 d2 d3 lam)
          if expected != claim then failure
          let (t2, b0) ← sampleChallengeExt5With H t
          let (t3, b1) ← sampleChallengeExt5With H t2
          pure (ForInStep.yield (c, t3, #[b0, b1] ++ uL,
            foldQuad n0 n1 n2 n3 b0 b1, foldQuad d0 d1 d2 d3 b0 b1))) =
      some (c1, t1, r1, vN1, vD1) →
      r1.size = d + gkrSpecsAritySum ls ∧ Nonempty (GkrTransChain d ls r0 vN0 vD0 r1 vN1 vD1) := by
    intro ls
    induction ls with
    | nil =>
      intro d c0 c1 t0 t1 r0 r1 vN0 vD0 vN1 vD1 _ hr0 hl
      simp only [List.forIn_nil, pure, Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨_, _, rfl, rfl, rfl⟩
      exact ⟨by simp [gkrSpecsAritySum, hr0], ⟨⟨hr0, rfl, rfl, rfl⟩⟩⟩
    | cons spec rest ih =>
      intro d c0 c1 t0 t1 r0 r1 vN0 vD0 vN1 vD1 hval hr0 hl
      rcases hval with ⟨hbit, hspec, hrest⟩
      rw [List.forIn_cons] at hl
      rcases Option.bind_eq_some_iff.mp hl with ⟨stepRes, hstep, htail⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t1', lam⟩, _, hstep⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨cS, tS, claimEnd, uL⟩, hscLoop, hstep⟩
      obtain ⟨huL0, tr, hchk0, hclm0, hchals0⟩ := sumcheckLoop_refines spec.bitDepth hscLoop
      have huL : uL.size = d := by rw [size_mkEmpty_gkr, Nat.zero_add, hbit] at huL0; exact huL0
      rcases option_ite_bind_eq_some _ _ _ _ _ hstep with ⟨eqV, heqV, hstep⟩
      have heqVM : eqV.toModel = Multilinear.eqPoly (Qrom.arrayToFinExt5 d r0) (Qrom.arrayToFinExt5 d uL) := by
        rw [hbit] at heqV; exact eqEval_refines_gkr hr0 huL heqV
      have hinitM : (vN0.add (lam.mul vD0)).toModel = vN0.toModel + lam.toModel * vD0.toModel := by
        rw [ext5_toModel_add, ext5_toModel_mul]
      rcases hspec with ⟨har, hdeg⟩ | ⟨har, hdeg⟩
      · simp only [har, beq_self_eq_true, ↓reduceIte] at hstep
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨cQ, quad⟩, _, hstep⟩
        by_cases hcmp : eqV.mul (gate2Ary quad[0]! quad[1]! quad[2]! quad[3]! lam) != claimEnd
        · simp only [hcmp, ↓reduceIte] at hstep; cases hstep
        simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at hstep
        have hcmpEq : eqV.mul (gate2Ary quad[0]! quad[1]! quad[2]! quad[3]! lam) = claimEnd := by
          simpa [bne_iff_ne] using hcmp
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t2, b0⟩, _, hstep⟩
        simp only [pure, Option.some.injEq] at hstep; subst hstep
        have hrMid : (#[b0] ++ uL).size = d + spec.arity := by simp [huL, har]; omega
        obtain ⟨hr1Sz, ⟨tailCh⟩⟩ := ih (d + spec.arity) cQ c1 t2 t1 (#[b0] ++ uL) r1
          (Cryptix.CertiWHIR.foldPair b0 quad[0]! quad[1]!)
          (Cryptix.CertiWHIR.foldPair b0 quad[2]! quad[3]!) vN1 vD1 hrest hrMid htail
        let tr' : Transcript Fp5Model[X] (fun _ => Fp5Model) d := hbit ▸ tr
        have hchk : scChecks 3 (vN0.toModel + lam.toModel * vD0.toModel) tr' := by
          dsimp only [tr']; subst hbit; rw [← hdeg, ← hinitM]; exact hchk0
        have hchals : scChals tr' = List.ofFn (Qrom.arrayToFinExt5 d uL) := by
          dsimp only [tr']; subst hbit; rw [hchals0, size_mkEmpty_gkr, array_map_toList_ofFn' uL huL]
        have hclm : scClaim (vN0.toModel + lam.toModel * vD0.toModel) tr' =
            Multilinear.eqPoly (Qrom.arrayToFinExt5 d r0) (Qrom.arrayToFinExt5 d uL) *
              gate2AryM quad[0]!.toModel quad[1]!.toModel quad[2]!.toModel quad[3]!.toModel lam.toModel := by
          dsimp only [tr']; subst hbit; rw [← hinitM, hclm0, ← hcmpEq, ext5_toModel_mul, heqVM, gate2Ary_toModel]
        refine ⟨by simp [gkrSpecsAritySum, hr1Sz]; omega,
          ⟨⟨#[b0] ++ uL, Cryptix.CertiWHIR.foldPair b0 quad[0]! quad[1]!,
            Cryptix.CertiWHIR.foldPair b0 quad[2]! quad[3]!, ⟨hr0⟩,
            .bin hbit har hdeg lam uL huL tr' quad[0]! quad[1]! quad[2]! quad[3]! b0
              hchk hchals hclm rfl rfl rfl, tailCh⟩⟩⟩
      · have hne1 : (spec.arity == 1) = false := by simp [har]
        simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hstep
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨cO, oct⟩, _, hstep⟩
        by_cases hcmp : eqV.mul (gate4Ary oct[0]! oct[1]! oct[2]! oct[3]! oct[4]! oct[5]! oct[6]! oct[7]! lam) != claimEnd
        · simp only [hcmp, ↓reduceIte] at hstep; cases hstep
        simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at hstep
        have hcmpEq : eqV.mul (gate4Ary oct[0]! oct[1]! oct[2]! oct[3]! oct[4]! oct[5]! oct[6]! oct[7]! lam) = claimEnd := by
          simpa [bne_iff_ne] using hcmp
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t2, b0⟩, _, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t3, b1⟩, _, hstep⟩
        simp only [pure, Option.some.injEq] at hstep; subst hstep
        have hrMid : (#[b0, b1] ++ uL).size = d + spec.arity := by simp [huL, har]; omega
        obtain ⟨hr1Sz, ⟨tailCh⟩⟩ := ih (d + spec.arity) cO c1 t3 t1 (#[b0, b1] ++ uL) r1
          (foldQuad oct[0]! oct[1]! oct[2]! oct[3]! b0 b1)
          (foldQuad oct[4]! oct[5]! oct[6]! oct[7]! b0 b1) vN1 vD1 hrest hrMid htail
        let tr' : Transcript Fp5Model[X] (fun _ => Fp5Model) d := hbit ▸ tr
        have hchk : scChecks 5 (vN0.toModel + lam.toModel * vD0.toModel) tr' := by
          dsimp only [tr']; subst hbit; rw [← hdeg, ← hinitM]; exact hchk0
        have hchals : scChals tr' = List.ofFn (Qrom.arrayToFinExt5 d uL) := by
          dsimp only [tr']; subst hbit; rw [hchals0, size_mkEmpty_gkr, array_map_toList_ofFn' uL huL]
        have hclm : scClaim (vN0.toModel + lam.toModel * vD0.toModel) tr' =
            Multilinear.eqPoly (Qrom.arrayToFinExt5 d r0) (Qrom.arrayToFinExt5 d uL) *
              gate4AryM oct[0]!.toModel oct[1]!.toModel oct[2]!.toModel oct[3]!.toModel
                oct[4]!.toModel oct[5]!.toModel oct[6]!.toModel oct[7]!.toModel lam.toModel := by
          dsimp only [tr']; subst hbit; rw [← hinitM, hclm0, ← hcmpEq, ext5_toModel_mul, heqVM, gate4Ary_toModel]
        refine ⟨by simp [gkrSpecsAritySum, hr1Sz]; omega,
          ⟨⟨#[b0, b1] ++ uL, foldQuad oct[0]! oct[1]! oct[2]! oct[3]! b0 b1,
            foldQuad oct[4]! oct[5]! oct[6]! oct[7]! b0 b1, ⟨hr0⟩,
            .quad hbit har hdeg lam uL huL tr'
              oct[0]! oct[1]! oct[2]! oct[3]! oct[4]! oct[5]! oct[6]! oct[7]! b0 b1
              hchk hchals hclm rfl rfl rfl, tailCh⟩⟩⟩
  obtain ⟨hrSz, hch⟩ := hgo (gkrLayerSchedule lGkr).toList 0 cur1 cF _ tF #[] rF
    (pubRat.mul den0) den0 vNF vDF (gkrLayerSchedule_valid lGkr).1 rfl hloop
  refine ⟨den0, hdenNe, ?_, hch⟩
  rw [hrSz, Nat.zero_add, (gkrLayerSchedule_valid lGkr).2]

/-- **Complete Transparent GKR Root Extraction Theorem:**
Given `den0 ≠ 0`, an unpacked transparent chain `chain`, matching leaf MLEs, and `¬ BadGkrTransChain`,
extracts `rootN = pubRat.toModel * rootD ∧ rootD ≠ 0`! -/
theorem gkrTrans_extract_root {lGkr : ℕ}
    {pubRat den0 vNum vDen : GoldilocksExt5} {rLu : Array GoldilocksExt5}
    (hdenNe : den0 ≠ GoldilocksExt5.zero)
    (chain : GkrTransChain 0 (gkrLayerSchedule lGkr).toList #[] (pubRat.mul den0) den0 rLu vNum vDen)
    (leafN leafD : (Fin lGkr → Bool) → Fp5Model)
    (hleafN : vNum.toModel = Multilinear.mleEval leafN (Qrom.arrayToFinExt5 lGkr rLu))
    (hleafD : vDen.toModel = Multilinear.mleEval leafD (Qrom.arrayToFinExt5 lGkr rLu))
    (hgood : ¬ BadGkrTransChain chain
      (castCube (by rw [Nat.zero_add, (gkrLayerSchedule_valid lGkr).2]) leafN)
      (castCube (by rw [Nat.zero_add, (gkrLayerSchedule_valid lGkr).2]) leafD)) :
    (gkrTreeRoot leafN leafD).1 = pubRat.toModel * (gkrTreeRoot leafN leafD).2 ∧
    (gkrTreeRoot leafN leafD).2 ≠ 0 := by
  have hsum : 0 + gkrSpecsAritySum (gkrLayerSchedule lGkr).toList = lGkr := by
    rw [Nat.zero_add, (gkrLayerSchedule_valid lGkr).2]
  have hLN : vNum.toModel =
      Multilinear.mleEval (castCube hsum leafN)
        (Qrom.arrayToFinExt5 (0 + gkrSpecsAritySum (gkrLayerSchedule lGkr).toList) rLu) := by
    rw [hleafN, castCube_mleEval]; congr 1
  have hLD : vDen.toModel =
      Multilinear.mleEval (castCube hsum leafD)
        (Qrom.arrayToFinExt5 (0 + gkrSpecsAritySum (gkrLayerSchedule lGkr).toList) rLu) := by
    rw [hleafD, castCube_mleEval]; congr 1
  obtain ⟨h0N, h0D⟩ := gkrTransChain_extract chain (castCube hsum leafN) (castCube hsum leafD) hLN hLD hgood
  have hmle0 : ∀ (f : (Fin 0 → Bool) → Fp5Model) (r : Fin 0 → Fp5Model),
      Multilinear.mleEval f r = f Fin.elim0 := fun f r => by
    unfold Multilinear.mleEval Multilinear.eqPoly
    rw [Finset.sum_eq_single Fin.elim0]
    · simp
    · intro u _ hu; exact absurd (funext fun i => Fin.elim0 i) hu
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmle0] at h0N h0D
  change (pubRat.mul den0).toModel = (gkrTreeRoot leafN leafD).1 at h0N
  change den0.toModel = (gkrTreeRoot leafN leafD).2 at h0D
  refine ⟨?_, ?_⟩
  · rw [← h0N, ← h0D, ext5_toModel_mul]
  · rw [← h0D]
    intro h0
    exact hdenNe (toModel_injective (h0.trans ext5_toModel_zero.symm))

/-! ### ZK GKR Unpacked Layer Witness & Inductive Extraction -/

/-- Unpacked single-layer witness from one step of `verifyGkrLogupZkWith` (zero-index inductive). -/
inductive GkrZkStepWitness (d : ℕ) (rCur : Array GoldilocksExt5) (yCur vNum vDen : GoldilocksExt5)
    (spec : GkrLayerSpec) (rec : GkrZkLayerRecord) (rNext : Array GoldilocksExt5)
    (yNextOut vNumNext vDenNext : GoldilocksExt5) : Type where
  | bin (hbit : spec.bitDepth = d) (har : spec.arity = 1) (hdeg : spec.deg = 3)
      (lam offsetK yNext gEval : GoldilocksExt5) (hyNextNe1 : yNext ≠ GoldilocksExt5.one)
      (uL : Array GoldilocksExt5) (huL : uL.size = d)
      (tr : Transcript Fp5Model[X] (fun _ => Fp5Model) (d + 1))
      (hn0 hn1 hd0 hd1 b0 : GoldilocksExt5)
      (hchk : scChecks 3 (vNum.toModel + lam.toModel * vDen.toModel + offsetK.toModel) tr)
      (hchals : scChals tr = List.ofFn (Fin.snoc (Qrom.arrayToFinExt5 d uL) yNext.toModel))
      (hclm : scClaim (vNum.toModel + lam.toModel * vDen.toModel + offsetK.toModel) tr =
        (1 - yCur.toModel) * (Multilinear.eqPoly (Qrom.arrayToFinExt5 d rCur) (Qrom.arrayToFinExt5 d uL) *
          (1 - yNext.toModel)) *
          gate2AryM hn0.toModel hn1.toModel hd0.toModel hd1.toModel lam.toModel + gEval.toModel)
      (hrec : rec = { spec, rCur, yCur, lam, offset := offsetK, uL, yNext, gEval })
      (hrNext : rNext = #[b0] ++ uL)
      (hyNext : yNextOut = yNext)
      (hvNumNext : vNumNext = Cryptix.CertiWHIR.foldPair b0 hn0 hn1)
      (hvDenNext : vDenNext = Cryptix.CertiWHIR.foldPair b0 hd0 hd1)
  | quad (hbit : spec.bitDepth = d) (har : spec.arity = 2) (hdeg : spec.deg = 5)
      (lam offsetK yNext gEval : GoldilocksExt5) (hyNextNe1 : yNext ≠ GoldilocksExt5.one)
      (uL : Array GoldilocksExt5) (huL : uL.size = d)
      (tr : Transcript Fp5Model[X] (fun _ => Fp5Model) (d + 1))
      (hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3 b0 b1 : GoldilocksExt5)
      (hchk : scChecks 5 (vNum.toModel + lam.toModel * vDen.toModel + offsetK.toModel) tr)
      (hchals : scChals tr = List.ofFn (Fin.snoc (Qrom.arrayToFinExt5 d uL) yNext.toModel))
      (hclm : scClaim (vNum.toModel + lam.toModel * vDen.toModel + offsetK.toModel) tr =
        (1 - yCur.toModel) * (Multilinear.eqPoly (Qrom.arrayToFinExt5 d rCur) (Qrom.arrayToFinExt5 d uL) *
          (1 - yNext.toModel)) *
          gate4AryM hn0.toModel hn1.toModel hn2.toModel hn3.toModel
            hd0.toModel hd1.toModel hd2.toModel hd3.toModel lam.toModel + gEval.toModel)
      (hrec : rec = { spec, rCur, yCur, lam, offset := offsetK, uL, yNext, gEval })
      (hrNext : rNext = #[b0, b1] ++ uL)
      (hyNext : yNextOut = yNext)
      (hvNumNext : vNumNext = foldQuad hn0 hn1 hn2 hn3 b0 b1)
      (hvDenNext : vDenNext = foldQuad hd0 hd1 hd2 hd3 b0 b1)

/-- Full unpacked chain of ZK GKR layer witnesses along `ls` (structural recursion on `ls`,
zero dependent-index overhead!). -/
def GkrZkChain :
    (k d : ℕ) → (ls : List GkrLayerSpec) → (recs : List GkrZkLayerRecord) →
    Array GoldilocksExt5 → GoldilocksExt5 → GoldilocksExt5 → GoldilocksExt5 →
    Array GoldilocksExt5 → GoldilocksExt5 → GoldilocksExt5 → GoldilocksExt5 → Type
  | _, d, [], [], r0, y0, vN0, vD0, rEnd, yEnd, vNEnd, vDEnd =>
    PLift (r0.size = d ∧ rEnd = r0 ∧ yEnd = y0 ∧ vNEnd = vN0 ∧ vDEnd = vD0)
  | k, d, spec :: rest, rItem :: restRecs, r0, y0, vN0, vD0, rEnd, yEnd, vNEnd, vDEnd =>
    Σ' (rMid : Array GoldilocksExt5) (yMid vNMid vDMid : GoldilocksExt5),
      PLift (r0.size = d) ×
      GkrZkStepWitness d r0 y0 vN0 vD0 spec rItem rMid yMid vNMid vDMid ×
      GkrZkChain (k + 1) (d + spec.arity) rest restRecs rMid yMid vNMid vDMid rEnd yEnd vNEnd vDEnd
  | _, _, _, _, _, _, _, _, _, _, _, _ => PEmpty

/-- Combined bad event along an unpacked ZK GKR chain (`BadGkrLam ∨ SumcheckHasFlip ∨ BadGkrFold`
across all layers). -/
def BadGkrZkChain (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout) (pubRat : GoldilocksExt5) :
    {k d : ℕ} → {ls : List GkrLayerSpec} → {recs : List GkrZkLayerRecord} →
    {r0 rEnd : Array GoldilocksExt5} → {y0 yEnd vN0 vD0 vNEnd vDEnd : GoldilocksExt5} →
    GkrZkChain k d ls recs r0 y0 vN0 vD0 rEnd yEnd vNEnd vDEnd →
    ((Fin (d + gkrSpecsAritySum ls) → Bool) → Fp5Model) →
    ((Fin (d + gkrSpecsAritySum ls) → Bool) → Fp5Model) → Prop
  | _, _, [], [], _, _, _, _, _, _, _, _, _, _, _ => False
  | k, d, spec :: rest, _ :: _, r0, _, y0, _, vN0, vD0, _, _, ⟨_, _, _, _, _, step, tail⟩, leafN, leafD =>
    let hEq : (d + spec.arity) + gkrSpecsAritySum rest = d + gkrSpecsAritySum (spec :: rest) := by
      simp [gkrSpecsAritySum]; omega
    let leafN' := castCube hEq leafN
    let leafD' := castCube hEq leafD
    let (cN, cD) := gkrFoldList (d + spec.arity) rest leafN' leafD'
    let childOff := layout.childRandOff[k]!
    let polyOff := layout.gkrPolyOff[k]!
    let rNumCur := gkrSpillRNum g layout k pubRat r0
    let rDenCur := gkrSpillRDen g layout k r0
    BadGkrZkChain g layout pubRat tail leafN' leafD' ∨
    match step with
    | .bin _ har _ lam offsetK yNext _ _ uL _ tr hn0 hn1 hd0 hd1 b0 _ _ _ _ _ _ _ _ =>
      let cN1 : (Fin (d + 1) → Bool) → Fp5Model := castCube (by omega) cN
      let cD1 : (Fin (d + 1) → Bool) → Fp5Model := castCube (by omega) cD
      let rCurM := Qrom.arrayToFinExt5 d r0
      let uLM := Qrom.arrayToFinExt5 d uL
      BadGkrLam (vN0.toModel - y0.toModel * rNumCur) (vD0.toModel - y0.toModel * rDenCur)
        ((1 - y0.toModel) * Multilinear.mleEval (gkrStep2Num cN1 cD1) rCurM)
        ((1 - y0.toModel) * Multilinear.mleEval (gkrStep2Den cD1) rCurM) lam.toModel ∨
      SumcheckHasFlip 3
        (partialHypercubeSum (gkr2IntegrandZk cN1 cD1 g childOff polyOff rCurM y0.toModel lam.toModel))
        (vN0.toModel + lam.toModel * vD0.toModel + offsetK.toModel) tr ∨
      BadGkrFold2 hn0.toModel hn1.toModel hd0.toModel hd1.toModel
        ((1 - yNext.toModel) * Multilinear.mleEval (fun v => cN1 (Fin.cons false v)) uLM + yNext.toModel * g childOff)
        ((1 - yNext.toModel) * Multilinear.mleEval (fun v => cN1 (Fin.cons true v)) uLM + yNext.toModel * g (childOff + 1))
        ((1 - yNext.toModel) * Multilinear.mleEval (fun v => cD1 (Fin.cons false v)) uLM + yNext.toModel * g (childOff + 2))
        ((1 - yNext.toModel) * Multilinear.mleEval (fun v => cD1 (Fin.cons true v)) uLM + yNext.toModel * g (childOff + 3))
        b0.toModel
    | .quad _ har _ lam offsetK yNext _ _ uL _ tr hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3 b0 b1 _ _ _ _ _ _ _ _ =>
      let cN2 : (Fin (d + 2) → Bool) → Fp5Model := castCube (by omega) cN
      let cD2 : (Fin (d + 2) → Bool) → Fp5Model := castCube (by omega) cD
      let rCurM := Qrom.arrayToFinExt5 d r0
      let uLM := Qrom.arrayToFinExt5 d uL
      BadGkrLam (vN0.toModel - y0.toModel * rNumCur) (vD0.toModel - y0.toModel * rDenCur)
        ((1 - y0.toModel) * Multilinear.mleEval (gkrStep4Num cN2 cD2) rCurM)
        ((1 - y0.toModel) * Multilinear.mleEval (gkrStep4Den cD2) rCurM) lam.toModel ∨
      SumcheckHasFlip 5
        (partialHypercubeSum (gkr4IntegrandZk cN2 cD2 g childOff polyOff rCurM y0.toModel lam.toModel))
        (vN0.toModel + lam.toModel * vD0.toModel + offsetK.toModel) tr ∨
      BadGkrFold4 hn0.toModel hn1.toModel hn2.toModel hn3.toModel
        hd0.toModel hd1.toModel hd2.toModel hd3.toModel
        ((1 - yNext.toModel) * Multilinear.mleEval (fun v => cN2 (cons2 false false v)) uLM + yNext.toModel * g childOff)
        ((1 - yNext.toModel) * Multilinear.mleEval (fun v => cN2 (cons2 true false v)) uLM + yNext.toModel * g (childOff + 1))
        ((1 - yNext.toModel) * Multilinear.mleEval (fun v => cN2 (cons2 false true v)) uLM + yNext.toModel * g (childOff + 2))
        ((1 - yNext.toModel) * Multilinear.mleEval (fun v => cN2 (cons2 true true v)) uLM + yNext.toModel * g (childOff + 3))
        ((1 - yNext.toModel) * Multilinear.mleEval (fun v => cD2 (cons2 false false v)) uLM + yNext.toModel * g (childOff + 4))
        ((1 - yNext.toModel) * Multilinear.mleEval (fun v => cD2 (cons2 true false v)) uLM + yNext.toModel * g (childOff + 5))
        ((1 - yNext.toModel) * Multilinear.mleEval (fun v => cD2 (cons2 false true v)) uLM + yNext.toModel * g (childOff + 6))
        ((1 - yNext.toModel) * Multilinear.mleEval (fun v => cD2 (cons2 true true v)) uLM + yNext.toModel * g (childOff + 7))
        (fun i : Fin 2 => if i.val = 0 then b0.toModel else b1.toModel)
  | _, _, [], _ :: _, _, _, _, _, _, _, _, _, ch, _, _ => ch.elim
  | _, _, _ :: _, [], _, _, _, _, _, _, _, _, ch, _, _ => ch.elim

/-- Helper: extract both ZK GKR layer-`k` mask equations from `hdiscs0`. -/
theorem gkrZk_layer_discs_zero {g : Nat → Fp5Model} {layout : Hop4ZkMaskLayout}
    {pubRat : GoldilocksExt5} {records : Array GkrZkLayerRecord}
    {rLu : Array GoldilocksExt5} {yFinal lamNum lamDen offsetAir : GoldilocksExt5}
    {zAirExt : Array GoldilocksExt5} {maskEvalAir offsetSh : GoldilocksExt5}
    {zShExt : Array GoldilocksExt5} {maskEvalSh : GoldilocksExt5}
    (hdiscs0 : ∀ d ∈ hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
      lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh, d = 0)
    {k : ℕ} (hk : k < records.size) :
    let rRec := records[k]!
    let polyOff := layout.gkrPolyOff[k]!
    rRec.offset.toModel =
      zookMaskHypercubeSum g polyOff (rRec.spec.bitDepth + 1) rRec.spec.deg -
      gkrSpillModel g layout k pubRat rRec.rCur rRec.yCur GoldilocksExt5.one rRec.lam ∧
    rRec.gEval.toModel =
      zookMaskEval g polyOff rRec.spec.deg (rRec.uL.push rRec.yNext) := by
  have hkMem : k ∈ List.range records.size := List.mem_range.mpr hk
  have hmem1 :
      zookMaskHypercubeSum g layout.gkrPolyOff[k]! (records[k]!.spec.bitDepth + 1) records[k]!.spec.deg -
        gkrSpillModel g layout k pubRat records[k]!.rCur records[k]!.yCur GoldilocksExt5.one records[k]!.lam -
        records[k]!.offset.toModel ∈
      hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
        lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh := by
    unfold hop4ZkMaskDiscrepancies
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, hkMem, ?_⟩)
    simp
  have hmem2 :
      zookMaskEval g layout.gkrPolyOff[k]! records[k]!.spec.deg (records[k]!.uL.push records[k]!.yNext) -
        records[k]!.gEval.toModel ∈
      hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
        lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh := by
    unfold hop4ZkMaskDiscrepancies
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, hkMem, ?_⟩)
    simp
  exact ⟨(sub_eq_zero.mp (hdiscs0 _ hmem1)).symm, (sub_eq_zero.mp (hdiscs0 _ hmem2)).symm⟩

private theorem arrayToFinExt5_push {d : ℕ} (u : Array GoldilocksExt5) (y : GoldilocksExt5)
    (hu : u.size = d) :
    Qrom.arrayToFinExt5 (d + 1) (u.push y) = Fin.snoc (Qrom.arrayToFinExt5 d u) y.toModel := by
  subst hu
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · unfold Qrom.arrayToFinExt5
    rw [Fin.val_last, getElem!_pos (u.push y) u.size (by simp), Array.getElem_push_eq, Fin.snoc_last]
  · unfold Qrom.arrayToFinExt5
    rw [Fin.val_castSucc, getElem!_pos (u.push y) j.val (by simp [Nat.lt_succ_of_lt j.isLt]),
        Array.getElem_push_lt j.isLt, ← getElem!_pos u j.val j.isLt, Fin.snoc_castSucc]

/-- **Bottom-Up Inductive Extraction Along Any ZK GKR Chain:** -/
theorem gkrZkChain_extract {g : Nat → Fp5Model} {layout : Hop4ZkMaskLayout}
    {pubRat : GoldilocksExt5} {allRecs : Array GkrZkLayerRecord}
    (hLayerMatch : ∀ i < allRecs.size, layout.layers[i]! = allRecs[i]!.spec)
    (hRecDisc : ∀ i < allRecs.size,
      let rRec := allRecs[i]!
      let polyOff := layout.gkrPolyOff[i]!
      rRec.offset.toModel =
        zookMaskHypercubeSum g polyOff (rRec.spec.bitDepth + 1) rRec.spec.deg -
        gkrSpillModel g layout i pubRat rRec.rCur rRec.yCur GoldilocksExt5.one rRec.lam ∧
      rRec.gEval.toModel = zookMaskEval g polyOff rRec.spec.deg (rRec.uL.push rRec.yNext))
    {k d : ℕ} {ls : List GkrLayerSpec} {recs : List GkrZkLayerRecord}
    {r0 rEnd : Array GoldilocksExt5} {y0 yEnd vN0 vD0 vNEnd vDEnd : GoldilocksExt5}
    (chain : GkrZkChain k d ls recs r0 y0 vN0 vD0 rEnd yEnd vNEnd vDEnd)
    (hRecsMatch : k + recs.length = allRecs.size ∧
      ∀ j (hj : j < recs.length), allRecs[k + j]! = recs[j]'hj)
    (leafN leafD : (Fin (d + gkrSpecsAritySum ls) → Bool) → Fp5Model)
    (hleafN : vNEnd.toModel - yEnd.toModel * gkrSpillRNum g layout allRecs.size pubRat rEnd =
      (1 - yEnd.toModel) * Multilinear.mleEval leafN (Qrom.arrayToFinExt5 (d + gkrSpecsAritySum ls) rEnd))
    (hleafD : vDEnd.toModel - yEnd.toModel * gkrSpillRDen g layout allRecs.size rEnd =
      (1 - yEnd.toModel) * Multilinear.mleEval leafD (Qrom.arrayToFinExt5 (d + gkrSpecsAritySum ls) rEnd))
    (hgood : ¬ BadGkrZkChain g layout pubRat chain leafN leafD) :
    vN0.toModel - y0.toModel * gkrSpillRNum g layout k pubRat r0 =
      (1 - y0.toModel) * Multilinear.mleEval (gkrFoldList d ls leafN leafD).1 (Qrom.arrayToFinExt5 d r0) ∧
    vD0.toModel - y0.toModel * gkrSpillRDen g layout k r0 =
      (1 - y0.toModel) * Multilinear.mleEval (gkrFoldList d ls leafN leafD).2 (Qrom.arrayToFinExt5 d r0) := by
  induction ls generalizing k d recs r0 y0 vN0 vD0 with
  | nil =>
    cases recs with
    | cons _ _ => exact chain.elim
    | nil =>
      rcases chain with ⟨_, rfl, rfl, rfl, rfl⟩
      have hkeq : k = allRecs.size := by simpa using hRecsMatch.1
      subst hkeq
      simp only [gkrFoldList]
      rw [hleafN, hleafD, castCube_mleEval, castCube_mleEval]
      exact ⟨rfl, rfl⟩
  | cons spec rest ih =>
    cases recs with
    | nil => exact chain.elim
    | cons rec restRecs =>
      rcases chain with ⟨rMid, yMid, vNMid, vDMid, ⟨hr0⟩, step, tail⟩
      have hEq : (d + spec.arity) + gkrSpecsAritySum rest = d + gkrSpecsAritySum (spec :: rest) := by
        simp [gkrSpecsAritySum]; omega
      let leafN' := castCube hEq leafN
      let leafD' := castCube hEq leafD
      have hleafN' : vNEnd.toModel - yEnd.toModel * gkrSpillRNum g layout allRecs.size pubRat rEnd =
          (1 - yEnd.toModel) * Multilinear.mleEval leafN'
            (Qrom.arrayToFinExt5 ((d + spec.arity) + gkrSpecsAritySum rest) rEnd) := by
        rw [hleafN, castCube_mleEval]; congr 2
      have hleafD' : vDEnd.toModel - yEnd.toModel * gkrSpillRDen g layout allRecs.size rEnd =
          (1 - yEnd.toModel) * Multilinear.mleEval leafD'
            (Qrom.arrayToFinExt5 ((d + spec.arity) + gkrSpecsAritySum rest) rEnd) := by
        rw [hleafD, castCube_mleEval]; congr 2
      have hTailMatch : (k + 1) + restRecs.length = allRecs.size ∧
          ∀ j (hj : j < restRecs.length), allRecs[(k + 1) + j]! = restRecs[j]'hj := by
        have hlen := hRecsMatch.1
        simp only [List.length_cons] at hlen
        refine ⟨by omega, fun j hj => ?_⟩
        have h1 := hRecsMatch.2 (j + 1) (by simp; omega)
        simpa [show k + (j + 1) = (k + 1) + j by omega] using h1
      have hnotTail : ¬ BadGkrZkChain g layout pubRat tail leafN' leafD' := fun h => hgood (Or.inl h)
      obtain ⟨hmidN, hmidD⟩ := ih tail hTailMatch leafN' leafD' hleafN' hleafD' hnotTail
      have hkLt : k < allRecs.size := by have := hRecsMatch.1; simp only [List.length_cons] at this; omega
      have hrecK : allRecs[k]! = rec := by
        simpa [Nat.add_zero] using hRecsMatch.2 0 (Nat.zero_lt_succ _)
      have hlayK : layout.layers[k]! = rec.spec := (hLayerMatch k hkLt).trans (congrArg GkrZkLayerRecord.spec hrecK)
      obtain ⟨hoff0, hgev0⟩ := hRecDisc k hkLt
      rw [hrecK] at hoff0 hgev0
      cases step with
      | bin hbit har hdeg lam offsetK yNext gEval hyNextNe1 uL huL tr hn0 hn1 hd0 hd1 b0
          hchk hchals hclm hrecEq hrNext hyNextEq hvN hvD =>
        have hnotStep : ¬ (BadGkrLam _ _ _ _ _ ∨ _ ∨ _) := fun h => hgood (Or.inr h)
        have hnoLam : ¬ BadGkrLam _ _ _ _ _ := fun h => hnotStep (Or.inl h)
        have hnoFlip : ¬ SumcheckHasFlip 3 _ _ tr := fun h => hnotStep (Or.inr (Or.inl h))
        have hnoFold : ¬ BadGkrFold2 _ _ _ _ _ _ _ _ _ := fun h => hnotStep (Or.inr (Or.inr h))
        clear hgood hnotStep
        rw [hrecEq] at hoff0 hgev0 hlayK
        rw [hrNext, hyNextEq, hvN] at hmidN
        rw [hrNext, hyNextEq, hvD] at hmidD
        have hlayAr : layout.layers[k]!.arity = 1 := by simpa [har] using congrArg GkrLayerSpec.arity hlayK
        have hspN : gkrSpillRNum g layout (k + 1) pubRat (#[b0] ++ uL) =
            (1 - b0.toModel) * g layout.childRandOff[k]! + b0.toModel * g (layout.childRandOff[k]! + 1) := by
          unfold gkrSpillRNum
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hlayAr]
          have h0 : (#[b0] ++ uL)[0]! = b0 := by
            rw [getElem!_pos (#[b0] ++ uL) 0 (by simp), Array.getElem_append_left (by simp)]; rfl
          rw [h0]
        have hspD : gkrSpillRDen g layout (k + 1) (#[b0] ++ uL) =
            (1 - b0.toModel) * g (layout.childRandOff[k]! + 2) + b0.toModel * g (layout.childRandOff[k]! + 3) := by
          unfold gkrSpillRDen
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hlayAr]
          have h0 : (#[b0] ++ uL)[0]! = b0 := by
            rw [getElem!_pos (#[b0] ++ uL) 0 (by simp), Array.getElem_append_left (by simp)]; rfl
          rw [h0]
        have hoff : offsetK.toModel =
            zookMaskHypercubeSum g layout.gkrPolyOff[k]! (d + 1) 3 -
            y0.toModel * (gkrSpillRNum g layout k pubRat r0 + lam.toModel * gkrSpillRDen g layout k r0) := by
          rw [hoff0, hbit, hdeg, gkrSpillModel_eq_linear, ext5_toModel_one, one_mul]
        have hgev : gEval.toModel =
            zookMaskEvalFin g layout.gkrPolyOff[k]! 3 (Fin.snoc (Qrom.arrayToFinExt5 d uL) yNext.toModel) := by
          rw [hgev0, hdeg, ← zookMaskEvalFin_eq_zookMaskEval (n := d + 1) g layout.gkrPolyOff[k]! 3 (uL.push yNext) (by simp [huL]),
              arrayToFinExt5_push uL yNext huL]
        have hcN : foldPairM b0.toModel hn0.toModel hn1.toModel -
            yNext.toModel * ((1 - b0.toModel) * g layout.childRandOff[k]! +
              b0.toModel * g (layout.childRandOff[k]! + 1)) =
            (1 - yNext.toModel) * Multilinear.mleEval
              (castCube (by omega : d + 1 = d + spec.arity)
                (gkrFoldList (d + spec.arity) rest leafN' leafD').1)
              (Fin.cons b0.toModel (Qrom.arrayToFinExt5 d uL)) := by
          rw [← foldPair_toModel, ← hspN, hmidN, castCube_mleEval]
          congr 2; rw [← arrayToFinExt5_cons1 b0 uL huL]; funext i; rfl
        have hcD : foldPairM b0.toModel hd0.toModel hd1.toModel -
            yNext.toModel * ((1 - b0.toModel) * g (layout.childRandOff[k]! + 2) +
              b0.toModel * g (layout.childRandOff[k]! + 3)) =
            (1 - yNext.toModel) * Multilinear.mleEval
              (castCube (by omega : d + 1 = d + spec.arity)
                (gkrFoldList (d + spec.arity) rest leafN' leafD').2)
              (Fin.cons b0.toModel (Qrom.arrayToFinExt5 d uL)) := by
          rw [← foldPair_toModel, ← hspD, hmidD, castCube_mleEval]
          congr 2; rw [← arrayToFinExt5_cons1 b0 uL huL]; funext i; rfl
        obtain ⟨hN, hD⟩ := gkrLayer2_extract_zk _ _ g layout.childRandOff[k]! layout.gkrPolyOff[k]!
          hoff hgev hchk hchals hclm hcN hcD hnoLam hnoFlip hnoFold
        simp only [gkrFoldList, har, ↓reduceDIte]
        exact ⟨hN, hD⟩
      | quad hbit har hdeg lam offsetK yNext gEval hyNextNe1 uL huL tr
          hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3 b0 b1 hchk hchals hclm hrecEq hrNext hyNextEq hvN hvD =>
        have hnotStep : ¬ (BadGkrLam _ _ _ _ _ ∨ _ ∨ _) := fun h => hgood (Or.inr h)
        have hnoLam : ¬ BadGkrLam _ _ _ _ _ := fun h => hnotStep (Or.inl h)
        have hnoFlip : ¬ SumcheckHasFlip 5 _ _ tr := fun h => hnotStep (Or.inr (Or.inl h))
        have hnoFold : ¬ BadGkrFold4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := fun h => hnotStep (Or.inr (Or.inr h))
        clear hgood hnotStep
        rw [hrecEq] at hoff0 hgev0 hlayK
        rw [hrNext, hyNextEq, hvN] at hmidN
        rw [hrNext, hyNextEq, hvD] at hmidD
        have hlayAr : layout.layers[k]!.arity = 2 := by simpa [har] using congrArg GkrLayerSpec.arity hlayK
        have hne1Lay : layout.layers[k]!.arity ≠ 1 := by omega
        have h0arr : (#[b0, b1] ++ uL)[0]! = b0 := by
          rw [getElem!_pos (#[b0, b1] ++ uL) 0 (by simp), Array.getElem_append_left (by simp)]; rfl
        have h1arr : (#[b0, b1] ++ uL)[1]! = b1 := by
          rw [getElem!_pos (#[b0, b1] ++ uL) 1 (by simp; omega), Array.getElem_append_left (by simp)]; rfl
        have hspN : gkrSpillRNum g layout (k + 1) pubRat (#[b0, b1] ++ uL) =
            ((1 - b0.toModel) * (1 - b1.toModel)) * g layout.childRandOff[k]! +
            (b0.toModel * (1 - b1.toModel)) * g (layout.childRandOff[k]! + 1) +
            ((1 - b0.toModel) * b1.toModel) * g (layout.childRandOff[k]! + 2) +
            (b0.toModel * b1.toModel) * g (layout.childRandOff[k]! + 3) := by
          unfold gkrSpillRNum
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            hne1Lay, h0arr, h1arr]
        have hspD : gkrSpillRDen g layout (k + 1) (#[b0, b1] ++ uL) =
            ((1 - b0.toModel) * (1 - b1.toModel)) * g (layout.childRandOff[k]! + 4) +
            (b0.toModel * (1 - b1.toModel)) * g (layout.childRandOff[k]! + 5) +
            ((1 - b0.toModel) * b1.toModel) * g (layout.childRandOff[k]! + 6) +
            (b0.toModel * b1.toModel) * g (layout.childRandOff[k]! + 7) := by
          unfold gkrSpillRDen
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            hne1Lay, h0arr, h1arr]
        have hoff : offsetK.toModel =
            zookMaskHypercubeSum g layout.gkrPolyOff[k]! (d + 1) 5 -
            y0.toModel * (gkrSpillRNum g layout k pubRat r0 + lam.toModel * gkrSpillRDen g layout k r0) := by
          rw [hoff0, hbit, hdeg, gkrSpillModel_eq_linear, ext5_toModel_one, one_mul]
        have hgev : gEval.toModel =
            zookMaskEvalFin g layout.gkrPolyOff[k]! 5 (Fin.snoc (Qrom.arrayToFinExt5 d uL) yNext.toModel) := by
          rw [hgev0, hdeg, ← zookMaskEvalFin_eq_zookMaskEval (n := d + 1) g layout.gkrPolyOff[k]! 5 (uL.push yNext) (by simp [huL]),
              arrayToFinExt5_push uL yNext huL]
        have hcN : foldQuadM hn0.toModel hn1.toModel hn2.toModel hn3.toModel b0.toModel b1.toModel -
            yNext.toModel * (((1 - b0.toModel) * (1 - b1.toModel)) * g layout.childRandOff[k]! +
              (b0.toModel * (1 - b1.toModel)) * g (layout.childRandOff[k]! + 1) +
              ((1 - b0.toModel) * b1.toModel) * g (layout.childRandOff[k]! + 2) +
              (b0.toModel * b1.toModel) * g (layout.childRandOff[k]! + 3)) =
            (1 - yNext.toModel) * Multilinear.mleEval
              (castCube (by omega : d + 2 = d + spec.arity)
                (gkrFoldList (d + spec.arity) rest leafN' leafD').1)
              (cons2 b0.toModel b1.toModel (Qrom.arrayToFinExt5 d uL)) := by
          rw [← foldQuad_toModel, ← hspN, hmidN, castCube_mleEval]
          congr 2; rw [← arrayToFinExt5_cons2 b0 b1 uL huL]; funext i; rfl
        have hcD : foldQuadM hd0.toModel hd1.toModel hd2.toModel hd3.toModel b0.toModel b1.toModel -
            yNext.toModel * (((1 - b0.toModel) * (1 - b1.toModel)) * g (layout.childRandOff[k]! + 4) +
              (b0.toModel * (1 - b1.toModel)) * g (layout.childRandOff[k]! + 5) +
              ((1 - b0.toModel) * b1.toModel) * g (layout.childRandOff[k]! + 6) +
              (b0.toModel * b1.toModel) * g (layout.childRandOff[k]! + 7)) =
            (1 - yNext.toModel) * Multilinear.mleEval
              (castCube (by omega : d + 2 = d + spec.arity)
                (gkrFoldList (d + spec.arity) rest leafN' leafD').2)
              (cons2 b0.toModel b1.toModel (Qrom.arrayToFinExt5 d uL)) := by
          rw [← foldQuad_toModel, ← hspD, hmidD, castCube_mleEval]
          congr 2; rw [← arrayToFinExt5_cons2 b0 b1 uL huL]; funext i; rfl
        obtain ⟨hN, hD⟩ := gkrLayer4_extract_zk _ _ g layout.childRandOff[k]! layout.gkrPolyOff[k]!
          hoff hgev hchk hchals hclm hcN hcD hnoLam hnoFlip hnoFold
        have h21 : ¬ (2 = 1) := by decide
        simp only [gkrFoldList, har, h21, ↓reduceDIte]
        exact ⟨hN, hD⟩

/-- **Executable Unpacking of `verifyGkrLogupZkWith`:**
Simultaneously unpacks the complete `GkrZkChain` AND proves the exact `records.size` / `spec` / `uL.size`
invariants required by `hop4ZkMaskLayout_build_slotBounds`! -/
theorem verifyGkrLogupZkWith_unpack (H : WhirHashOracle) (lGkr : ℕ)
    (alphaLu pubRat : GoldilocksExt5) (cur curEnd : TwoCursor) (ch chEnd : V7Challenger)
    (rLu : Array GoldilocksExt5) (yFinal vNum vDen : GoldilocksExt5)
    (records : Array GkrZkLayerRecord)
    (h : verifyGkrLogupZkWith H lGkr alphaLu pubRat cur ch =
      some (curEnd, chEnd, rLu, yFinal, vNum, vDen, records)) :
    ∃ (y0 vDen0 : GoldilocksExt5),
      isBaseFieldExt5 alphaLu = false ∧
      y0 ≠ GoldilocksExt5.one ∧
      rLu.size = lGkr ∧
      records.size = (gkrLayerSchedule lGkr).size ∧
      (∀ k < records.size,
        records[k]!.spec = (gkrLayerSchedule lGkr)[k]! ∧
        records[k]!.uL.size = records[k]!.spec.bitDepth) ∧
      Nonempty (GkrZkChain 0 0 (gkrLayerSchedule lGkr).toList records.toList
        #[] y0 (pubRat.mul vDen0) vDen0 rLu yFinal vNum vDen) := by
  unfold verifyGkrLogupZkWith at h
  by_cases hbf : isBaseFieldExt5 alphaLu
  · simp only [hbf, ↓reduceIte] at h; cases h
  simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
  have hbfFalse : isBaseFieldExt5 alphaLu = false := by
    cases hb : isBaseFieldExt5 alphaLu; rfl; exact absurd hb hbf
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t0, y0⟩, _, h⟩
  by_cases hy01 : y0 == GoldilocksExt5.one
  · simp only [hy01, ↓reduceIte] at h; cases h
  simp only [hy01, Bool.false_eq_true, ↓reduceIte] at h
  have hy0Ne1 : y0 ≠ GoldilocksExt5.one := by simpa [beq_iff_eq] using hy01
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c0, vDen0⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cF, tF, rF, yF, vNF, vDF, recsF⟩, hloop, hret⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hret
  rcases hret with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← Array.forIn_toList] at hloop
  -- Induct on ANY valid list `ls` starting at prefix `recs0` (`recs0.size = k`)
  have hgo : ∀ (ls : List GkrLayerSpec) (d : ℕ)
      (c0 c1 : TwoCursor) (t0 t1 : V7Challenger)
      (r0 r1 : Array GoldilocksExt5) (y0' y1' vN0 vD0 vN1 vD1 : GoldilocksExt5)
      (recs0 recs1 : Array GkrZkLayerRecord),
      GkrSpecsValid d ls → r0.size = d →
      forIn (m := Option) ls (c0, t0, r0, y0', vN0, vD0, recs0) (fun spec st => do
        let (t1', lam) ← sampleChallengeExt5With H st.2.1
        let (c1', offsetK) ← st.1.readFrontExt5
        let mut c := c1'
        let mut t := observeTaggedWith H t1' .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty offsetK)
        let mut claim := (st.2.2.2.2.1.add (lam.mul st.2.2.2.2.2.1)).add offsetK
        let mut uL := Array.mkEmpty spec.bitDepth
        for _ in [0:spec.bitDepth] do
          let (c', t', alpha, nextClaim) ← recvSumcheckPolyWith H spec.deg claim c t
          c := c'; t := t'; claim := nextClaim; uL := uL.push alpha
        let (c2, t2, yNext, claimEnd) ← recvSumcheckPolyWith H spec.deg claim c t
        if yNext == GoldilocksExt5.one then failure
        c := c2; t := t2
        let eqV ← if spec.bitDepth == 0 then some GoldilocksExt5.one else eqEval st.2.2.1 uL
        let scale := (GoldilocksExt5.one.sub st.2.2.2.1).mul (eqV.mul (GoldilocksExt5.one.sub yNext))
        if spec.arity == 1 then
          let mut quad := Array.mkEmpty 4
          for _ in [0:4] do
            let (c', v) ← c.readFrontExt5; c := c'; quad := quad.push v
          t := observeExt5SliceWith H t quad
          let (hn0, hn1, hd0, hd1) := (quad[0]!, quad[1]!, quad[2]!, quad[3]!)
          let gateEnd := scale.mul (gate2Ary hn0 hn1 hd0 hd1 lam)
          let gEval := claimEnd.sub gateEnd
          let recs' := st.2.2.2.2.2.2.push {
            spec, rCur := st.2.2.1, yCur := st.2.2.2.1, lam, offset := offsetK, uL, yNext, gEval }
          let (t3, b0) ← sampleChallengeExt5With H t
          pure (ForInStep.yield (c, t3, #[b0] ++ uL, yNext,
            Cryptix.CertiWHIR.foldPair b0 hn0 hn1, Cryptix.CertiWHIR.foldPair b0 hd0 hd1, recs'))
        else
          let mut oct := Array.mkEmpty 8
          for _ in [0:8] do
            let (c', v) ← c.readFrontExt5; c := c'; oct := oct.push v
          t := observeExt5SliceWith H t oct
          let (hn0, hn1, hn2, hn3) := (oct[0]!, oct[1]!, oct[2]!, oct[3]!)
          let (hd0, hd1, hd2, hd3) := (oct[4]!, oct[5]!, oct[6]!, oct[7]!)
          let gateEnd := scale.mul (gate4Ary hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3 lam)
          let gEval := claimEnd.sub gateEnd
          let recs' := st.2.2.2.2.2.2.push {
            spec, rCur := st.2.2.1, yCur := st.2.2.2.1, lam, offset := offsetK, uL, yNext, gEval }
          let (t3, b0) ← sampleChallengeExt5With H t
          let (t4, b1) ← sampleChallengeExt5With H t3
          pure (ForInStep.yield (c, t4, #[b0, b1] ++ uL, yNext,
            foldQuad hn0 hn1 hn2 hn3 b0 b1, foldQuad hd0 hd1 hd2 hd3 b0 b1, recs'))) =
      some (c1, t1, r1, y1', vN1, vD1, recs1) →
      ∃ (added : List GkrZkLayerRecord) (hlen : added.length = ls.length),
        recs1.toList = recs0.toList ++ added ∧
        (∀ i (hi : i < added.length),
          (added[i]'hi).spec = ls[i]'(by omega) ∧
          (added[i]'hi).uL.size = (added[i]'hi).spec.bitDepth) ∧
        r1.size = d + gkrSpecsAritySum ls ∧
        Nonempty (GkrZkChain recs0.size d ls added r0 y0' vN0 vD0 r1 y1' vN1 vD1) := by
    intro ls
    induction ls with
    | nil =>
      intro d c0 c1 t0 t1 r0 r1 y0' y1' vN0 vD0 vN1 vD1 recs0 recs1 _ hr0 hl
      simp only [List.forIn_nil, pure, Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨[], rfl, by simp, fun _ hi => by simp at hi, by simp [gkrSpecsAritySum, hr0],
        ⟨⟨hr0, rfl, rfl, rfl, rfl⟩⟩⟩
    | cons spec rest ih =>
      intro d c0 c1 t0 t1 r0 r1 y0' y1' vN0 vD0 vN1 vD1 recs0 recs1 hval hr0 hl
      rcases hval with ⟨hbit, hspec, hrest⟩
      rw [List.forIn_cons] at hl
      rcases Option.bind_eq_some_iff.mp hl with ⟨stepRes, hstep, htail⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t1', lam⟩, _, hstep⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c1', offsetK⟩, _, hstep⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨cS, tS, claimMid, uL⟩, hscLoop, hstep⟩
      obtain ⟨huL0, trMid, hchkMid, hclmMid, hchalsMid⟩ := sumcheckLoop_refines spec.bitDepth hscLoop
      have huL : uL.size = d := by rw [size_mkEmpty_gkr, Nat.zero_add, hbit] at huL0; exact huL0
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c2, t2, yNext, claimEnd⟩, hrecvY, hstep⟩
      obtain ⟨_, qY, haccY, hevY⟩ := recvSumcheckPolyWith_refines hrecvY
      by_cases hyN1 : yNext == GoldilocksExt5.one
      · simp only [hyN1, ↓reduceIte] at hstep; cases hstep
      simp only [hyN1, Bool.false_eq_true, ↓reduceIte] at hstep
      have hyNextNe1 : yNext ≠ GoldilocksExt5.one := by simpa [beq_iff_eq] using hyN1
      rcases option_ite_bind_eq_some _ _ _ _ _ hstep with ⟨eqV, heqV, hstep⟩
      have heqVM : eqV.toModel = Multilinear.eqPoly (Qrom.arrayToFinExt5 d r0) (Qrom.arrayToFinExt5 d uL) := by
        rw [hbit] at heqV; exact eqEval_refines_gkr hr0 huL heqV
      have hinitM : ((vN0.add (lam.mul vD0)).add offsetK).toModel =
          vN0.toModel + lam.toModel * vD0.toModel + offsetK.toModel := by
        rw [ext5_toModel_add, ext5_toModel_add, ext5_toModel_mul]
      let trMidD : Transcript Fp5Model[X] (fun _ => Fp5Model) d := hbit ▸ trMid
      let trFull : Transcript Fp5Model[X] (fun _ => Fp5Model) (d + 1) := trMidD.snoc qY yNext.toModel
      have hchalsFull : scChals trFull = List.ofFn (Fin.snoc (Qrom.arrayToFinExt5 d uL) yNext.toModel) := by
        have hm : scChals trMidD = List.ofFn (Qrom.arrayToFinExt5 d uL) := by
          subst hbit; rw [hchalsMid, size_mkEmpty_gkr, array_map_toList_ofFn' uL huL]
        simp only [trFull, scChals, hm]
        exact list_ofFn_snoc' _ _
      rcases hspec with ⟨har, hdeg⟩ | ⟨har, hdeg⟩
      · simp only [har, beq_self_eq_true, ↓reduceIte] at hstep
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨cQ, quad⟩, _, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t3, b0⟩, _, hstep⟩
        simp only [pure, Option.some.injEq] at hstep; subst hstep
        let scale := (GoldilocksExt5.one.sub y0').mul (eqV.mul (GoldilocksExt5.one.sub yNext))
        let gateEnd := scale.mul (gate2Ary quad[0]! quad[1]! quad[2]! quad[3]! lam)
        let gEval := claimEnd.sub gateEnd
        let rec0 : GkrZkLayerRecord := { spec, rCur := r0, yCur := y0', lam, offset := offsetK, uL, yNext, gEval }
        have hrMid : (#[b0] ++ uL).size = d + spec.arity := by simp [huL, har]; omega
        obtain ⟨addedTail, haddLen, hrecsEq, haddSpec, hr1Sz, ⟨tailCh⟩⟩ :=
          ih (d + spec.arity) cQ c1 t3 t1 (#[b0] ++ uL) r1 yNext y1'
            (Cryptix.CertiWHIR.foldPair b0 quad[0]! quad[1]!)
            (Cryptix.CertiWHIR.foldPair b0 quad[2]! quad[3]!) vN1 vD1 (recs0.push rec0) recs1
            hrest hrMid htail
        have hchkFull : scChecks 3 (vN0.toModel + lam.toModel * vD0.toModel + offsetK.toModel) trFull := by
          subst hbit; rw [← hdeg, ← hinitM]
          exact ⟨hchkMid, by rwa [hclmMid]⟩
        have hclmFull : scClaim (vN0.toModel + lam.toModel * vD0.toModel + offsetK.toModel) trFull =
            (1 - y0'.toModel) * (Multilinear.eqPoly (Qrom.arrayToFinExt5 d r0) (Qrom.arrayToFinExt5 d uL) *
              (1 - yNext.toModel)) *
              gate2AryM quad[0]!.toModel quad[1]!.toModel quad[2]!.toModel quad[3]!.toModel lam.toModel +
            gEval.toModel := by
          rw [← hinitM]
          change qY.eval yNext.toModel = _
          rw [hevY]
          have hsub : gEval.toModel = claimEnd.toModel - gateEnd.toModel := ext5_toModel_sub _ _
          have hgM : gateEnd.toModel = (1 - y0'.toModel) *
              (Multilinear.eqPoly (Qrom.arrayToFinExt5 d r0) (Qrom.arrayToFinExt5 d uL) *
                (1 - yNext.toModel)) *
              gate2AryM quad[0]!.toModel quad[1]!.toModel quad[2]!.toModel quad[3]!.toModel lam.toModel := by
            dsimp only [gateEnd, scale]
            simp only [ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one, heqVM, gate2Ary_toModel,
              Nat.cast_one]
          rw [hsub, hgM]; ring
        have hszPush : (recs0.push rec0).size = recs0.size + 1 := by simp
        refine ⟨rec0 :: addedTail, by simp [haddLen],
          by simpa [Array.toList_push, List.append_assoc] using hrecsEq,
          ?_, by simp [gkrSpecsAritySum, hr1Sz]; omega,
          ⟨⟨#[b0] ++ uL, yNext, Cryptix.CertiWHIR.foldPair b0 quad[0]! quad[1]!,
            Cryptix.CertiWHIR.foldPair b0 quad[2]! quad[3]!, ⟨hr0⟩,
            .bin hbit har hdeg lam offsetK yNext gEval hyNextNe1 uL huL trFull
              quad[0]! quad[1]! quad[2]! quad[3]! b0 hchkFull hchalsFull hclmFull rfl rfl rfl rfl rfl,
            hszPush ▸ tailCh⟩⟩⟩
        intro i hi
        cases i with
        | zero => simp [rec0, huL, hbit]
        | succ i' => exact haddSpec i' (by simp at hi; omega)
      · have hne1 : (spec.arity == 1) = false := by simp [har]
        simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hstep
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨cO, oct⟩, _, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t3, b0⟩, _, hstep⟩
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t4, b1⟩, _, hstep⟩
        simp only [pure, Option.some.injEq] at hstep; subst hstep
        let scale := (GoldilocksExt5.one.sub y0').mul (eqV.mul (GoldilocksExt5.one.sub yNext))
        let gateEnd := scale.mul (gate4Ary oct[0]! oct[1]! oct[2]! oct[3]! oct[4]! oct[5]! oct[6]! oct[7]! lam)
        let gEval := claimEnd.sub gateEnd
        let rec0 : GkrZkLayerRecord := { spec, rCur := r0, yCur := y0', lam, offset := offsetK, uL, yNext, gEval }
        have hrMid : (#[b0, b1] ++ uL).size = d + spec.arity := by simp [huL, har]; omega
        obtain ⟨addedTail, haddLen, hrecsEq, haddSpec, hr1Sz, ⟨tailCh⟩⟩ :=
          ih (d + spec.arity) cO c1 t4 t1 (#[b0, b1] ++ uL) r1 yNext y1'
            (foldQuad oct[0]! oct[1]! oct[2]! oct[3]! b0 b1)
            (foldQuad oct[4]! oct[5]! oct[6]! oct[7]! b0 b1) vN1 vD1 (recs0.push rec0) recs1
            hrest hrMid htail
        have hchkFull : scChecks 5 (vN0.toModel + lam.toModel * vD0.toModel + offsetK.toModel) trFull := by
          subst hbit; rw [← hdeg, ← hinitM]
          exact ⟨hchkMid, by rwa [hclmMid]⟩
        have hclmFull : scClaim (vN0.toModel + lam.toModel * vD0.toModel + offsetK.toModel) trFull =
            (1 - y0'.toModel) * (Multilinear.eqPoly (Qrom.arrayToFinExt5 d r0) (Qrom.arrayToFinExt5 d uL) *
              (1 - yNext.toModel)) *
              gate4AryM oct[0]!.toModel oct[1]!.toModel oct[2]!.toModel oct[3]!.toModel
                oct[4]!.toModel oct[5]!.toModel oct[6]!.toModel oct[7]!.toModel lam.toModel +
            gEval.toModel := by
          rw [← hinitM]
          change qY.eval yNext.toModel = _
          rw [hevY]
          have hsub : gEval.toModel = claimEnd.toModel - gateEnd.toModel := ext5_toModel_sub _ _
          have hgM : gateEnd.toModel = (1 - y0'.toModel) *
              (Multilinear.eqPoly (Qrom.arrayToFinExt5 d r0) (Qrom.arrayToFinExt5 d uL) *
                (1 - yNext.toModel)) *
              gate4AryM oct[0]!.toModel oct[1]!.toModel oct[2]!.toModel oct[3]!.toModel
                oct[4]!.toModel oct[5]!.toModel oct[6]!.toModel oct[7]!.toModel lam.toModel := by
            dsimp only [gateEnd, scale]
            simp only [ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one, heqVM, gate4Ary_toModel,
              Nat.cast_one]
          rw [hsub, hgM]; ring
        have hszPush : (recs0.push rec0).size = recs0.size + 1 := by simp
        refine ⟨rec0 :: addedTail, by simp [haddLen],
          by simpa [Array.toList_push, List.append_assoc] using hrecsEq,
          ?_, by simp [gkrSpecsAritySum, hr1Sz]; omega,
          ⟨⟨#[b0, b1] ++ uL, yNext, foldQuad oct[0]! oct[1]! oct[2]! oct[3]! b0 b1,
            foldQuad oct[4]! oct[5]! oct[6]! oct[7]! b0 b1, ⟨hr0⟩,
            .quad hbit har hdeg lam offsetK yNext gEval hyNextNe1 uL huL trFull
              oct[0]! oct[1]! oct[2]! oct[3]! oct[4]! oct[5]! oct[6]! oct[7]! b0 b1
              hchkFull hchalsFull hclmFull rfl rfl rfl rfl rfl,
            hszPush ▸ tailCh⟩⟩⟩
        intro i hi
        cases i with
        | zero => simp [rec0, huL, hbit]
        | succ i' => exact haddSpec i' (by simp at hi; omega)
  obtain ⟨added, haddLen, hrecsEq, haddSpec, hrSz, hch⟩ :=
    hgo (gkrLayerSchedule lGkr).toList 0 c0 cF _ tF #[] rF y0 yF (pubRat.mul vDen0) vDen0 vNF vDF
      (Array.mkEmpty (gkrLayerSchedule lGkr).size) recsF (gkrLayerSchedule_valid lGkr).1 rfl hloop
  have hmkNil : (Array.mkEmpty (α := GkrZkLayerRecord) (gkrLayerSchedule lGkr).size).toList = [] := rfl
  rw [hmkNil, List.nil_append] at hrecsEq
  have hrecsSz : recsF.size = (gkrLayerSchedule lGkr).size := by
    rw [← Array.length_toList, hrecsEq, haddLen, Array.length_toList]
  refine ⟨y0, vDen0, hbfFalse, hy0Ne1, ?_, hrecsSz, ?_, ?_⟩
  · rw [hrSz, Nat.zero_add, (gkrLayerSchedule_valid lGkr).2]
  · intro k hk
    have hkA : k < added.length := by rw [← hrecsEq, Array.length_toList]; exact hk
    have hkL : k < (gkrLayerSchedule lGkr).size := by omega
    have hgetR : recsF[k]! = added[k]'hkA := by
      rw [getElem!_pos recsF k hk]
      have h1 : recsF.toList[k]'(by simp [hk]) = added[k]'hkA := by simp [hrecsEq]
      exact h1
    have hgetS : (gkrLayerSchedule lGkr)[k]! = (gkrLayerSchedule lGkr).toList[k]'(by simp [hkL]) := by
      rw [getElem!_pos (gkrLayerSchedule lGkr) k hkL]; rfl
    rw [hgetR, hgetS]
    exact haddSpec k hkA
  · rw [hrecsEq]; simpa [size_mkEmpty_gkr] using hch

/-- **Complete ZK GKR Root Extraction Theorem (Unconditional — ZERO `den0 ≠ 0` Gap!):**
Given `y0 ≠ 1`, `hdiscs0`, an unpacked ZK chain `chain`, matching `(1 - yFinal)`-scaled leaf MLEs
(from `whirVer_outer_air_extract_zk`), and `¬ BadGkrZkChain`, cancels `(1 - y0) ≠ 0` and extracts
`rootN = pubRat.toModel * rootD`! -/
theorem gkrZk_extract_root {m : ℕ} (hm : 5 ≤ m)
    {g : Nat → Fp5Model} {pubRat y0 vDen0 yFinal vNum vDen lamNum lamDen offsetAir
      maskEvalAir offsetSh maskEvalSh : GoldilocksExt5}
    {rLu zAirExt zShExt : Array GoldilocksExt5} {records : Array GkrZkLayerRecord}
    (hy0Ne1 : y0 ≠ GoldilocksExt5.one)
    (hrecSpec : records.size = (gkrLayerSchedule (m + 2)).size ∧
      ∀ k < records.size, records[k]!.spec = (gkrLayerSchedule (m + 2))[k]!)
    (hdiscs0 : ∀ d ∈ hop4ZkMaskDiscrepancies g (Hop4ZkMaskLayout.build m) pubRat records rLu yFinal
      lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh, d = 0)
    (chain : GkrZkChain 0 0 (gkrLayerSchedule (m + 2)).toList records.toList
      #[] y0 (pubRat.mul vDen0) vDen0 rLu yFinal vNum vDen)
    (leafN leafD : (Fin (m + 2) → Bool) → Fp5Model)
    (hleafN : vNum.toModel - yFinal.toModel * gkrSpillRNum g (Hop4ZkMaskLayout.build m) records.size pubRat rLu =
      (1 - yFinal.toModel) * Multilinear.mleEval leafN (Qrom.arrayToFinExt5 (m + 2) rLu))
    (hleafD : vDen.toModel - yFinal.toModel * gkrSpillRDen g (Hop4ZkMaskLayout.build m) records.size rLu =
      (1 - yFinal.toModel) * Multilinear.mleEval leafD (Qrom.arrayToFinExt5 (m + 2) rLu))
    (hgood : ¬ BadGkrZkChain g (Hop4ZkMaskLayout.build m) pubRat chain
      (castCube (by rw [Nat.zero_add, (gkrLayerSchedule_valid (m + 2)).2]) leafN)
      (castCube (by rw [Nat.zero_add, (gkrLayerSchedule_valid (m + 2)).2]) leafD)) :
    (gkrTreeRoot leafN leafD).1 = pubRat.toModel * (gkrTreeRoot leafN leafD).2 := by
  let _ := hm
  have hsum : 0 + gkrSpecsAritySum (gkrLayerSchedule (m + 2)).toList = m + 2 := by
    rw [Nat.zero_add, (gkrLayerSchedule_valid (m + 2)).2]
  have hLN : vNum.toModel - yFinal.toModel * gkrSpillRNum g (Hop4ZkMaskLayout.build m) records.size pubRat rLu =
      (1 - yFinal.toModel) * Multilinear.mleEval (castCube hsum leafN)
        (Qrom.arrayToFinExt5 (0 + gkrSpecsAritySum (gkrLayerSchedule (m + 2)).toList) rLu) := by
    rw [hleafN, castCube_mleEval]; congr 2
  have hLD : vDen.toModel - yFinal.toModel * gkrSpillRDen g (Hop4ZkMaskLayout.build m) records.size rLu =
      (1 - yFinal.toModel) * Multilinear.mleEval (castCube hsum leafD)
        (Qrom.arrayToFinExt5 (0 + gkrSpecsAritySum (gkrLayerSchedule (m + 2)).toList) rLu) := by
    rw [hleafD, castCube_mleEval]; congr 2
  have hLayMatch : ∀ i < records.size, (Hop4ZkMaskLayout.build m).layers[i]! = records[i]!.spec :=
    fun i hi => (hrecSpec.2 i hi).symm
  have hRecDisc : ∀ i < records.size,
      let rRec := records[i]!
      let polyOff := (Hop4ZkMaskLayout.build m).gkrPolyOff[i]!
      rRec.offset.toModel =
        zookMaskHypercubeSum g polyOff (rRec.spec.bitDepth + 1) rRec.spec.deg -
        gkrSpillModel g (Hop4ZkMaskLayout.build m) i pubRat rRec.rCur rRec.yCur GoldilocksExt5.one rRec.lam ∧
      rRec.gEval.toModel = zookMaskEval g polyOff rRec.spec.deg (rRec.uL.push rRec.yNext) :=
    fun i hi => gkrZk_layer_discs_zero hdiscs0 hi
  have hRecsMatch : 0 + records.toList.length = records.size ∧
      ∀ j (hj : j < records.toList.length), records[0 + j]! = records.toList[j]'hj := by
    refine ⟨by simp, fun j hj => ?_⟩
    simp only [Nat.zero_add]
    rw [getElem!_pos records j (by simpa using hj)]; rfl
  obtain ⟨h0N, h0D⟩ := gkrZkChain_extract hLayMatch hRecDisc chain hRecsMatch
    (castCube hsum leafN) (castCube hsum leafD) hLN hLD hgood
  have hmle0 : ∀ (f : (Fin 0 → Bool) → Fp5Model) (r : Fin 0 → Fp5Model),
      Multilinear.mleEval f r = f Fin.elim0 := fun f r => by
    unfold Multilinear.mleEval Multilinear.eqPoly
    rw [Finset.sum_eq_single Fin.elim0]
    · simp
    · intro u _ hu; exact absurd (funext fun i => Fin.elim0 i) hu
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmle0] at h0N h0D
  change (pubRat.mul vDen0).toModel - y0.toModel * gkrSpillRNum g (Hop4ZkMaskLayout.build m) 0 pubRat #[] =
    (1 - y0.toModel) * (gkrTreeRoot leafN leafD).1 at h0N
  change vDen0.toModel - y0.toModel * gkrSpillRDen g (Hop4ZkMaskLayout.build m) 0 #[] =
    (1 - y0.toModel) * (gkrTreeRoot leafN leafD).2 at h0D
  have hsp0N : gkrSpillRNum g (Hop4ZkMaskLayout.build m) 0 pubRat #[] = pubRat.toModel * g 0 := by
    simp [gkrSpillRNum]
  have hsp0D : gkrSpillRDen g (Hop4ZkMaskLayout.build m) 0 #[] = g 0 := by
    simp [gkrSpillRDen]
  rw [hsp0N, ext5_toModel_mul] at h0N
  rw [hsp0D] at h0D
  have hscaled : (1 - y0.toModel) * (gkrTreeRoot leafN leafD).1 =
      (1 - y0.toModel) * (pubRat.toModel * (gkrTreeRoot leafN leafD).2) := by
    linear_combination -h0N + pubRat.toModel * h0D
  have h1subNe : (1 : Fp5Model) - y0.toModel ≠ 0 := by
    intro h0
    have hy1 : y0.toModel = GoldilocksExt5.one.toModel := by
      rw [ext5_toModel_one]; exact (sub_eq_zero.mp h0).symm
    exact hy0Ne1 (toModel_injective hy1)
  exact mul_left_cancel₀ h1subNe hscaled

/-! ## 6. `computeSignedPubRat` Model & Unified `gkr_root_implies_balanced` (Transparent & ZK) -/

/-- Exact `ext5OfInt` model refinement: `(ext5OfInt m).toModel = (m : Fp5Model)`. -/
theorem ext5OfInt_toModel (m : Int) : (ext5OfInt m).toModel = (m : Fp5Model) := by
  unfold ext5OfInt
  split_ifs with h
  · rw [toModel_ext5OfNat]
    have hEq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg h
    rw [← Int.cast_natCast, hEq]
  · rw [ext5_toModel_neg, toModel_ext5OfNat]
    have hEq : -((-m).toNat : ℤ) = m := by omega
    rw [← Int.cast_natCast, ← Int.cast_neg, hEq]

/-- Negated verifier-side signed public boundary bus items entering `Model.Balanced`:
each `e ∈ signedPubEntries` with `e.mult ≠ 0` contributes `(-e.mult, tag :: vals)` so that
`∑_{trace} + ∑_{negSignedPub} = ∑_{trace} - pubRat`! -/
def negSignedPubBusItems (entries : Array SignedPubEntry) : List (Fp5Model × List Fp5Model) :=
  (entries.toList.filter fun e => e.mult != 0).map fun e =>
    (-(e.mult : Fp5Model), (e.tag : Fp5Model) :: e.vals.map GoldilocksExt5.toModel)

/-- Exact model refinement of `computeSignedPubRat`: whenever `computeSignedPubRat = some pubRat`,
every nonzero boundary entry has nonzero denominator `α - fp(β, e) ≠ 0` AND
`-pubRat.toModel = ∑_{it ∈ negSignedPubBusItems entries} it.1 / (α - (fpPoly it.2).eval β)`! -/
theorem computeSignedPubRat_toModel (alphaLu betaBus : GoldilocksExt5)
    (entries : Array SignedPubEntry) (pubRat : GoldilocksExt5)
    (h : computeSignedPubRat alphaLu betaBus entries = some pubRat) :
    (∀ it ∈ negSignedPubBusItems entries,
      alphaLu.toModel - (fpPoly it.2).eval betaBus.toModel ≠ 0) ∧
    -pubRat.toModel =
      ((negSignedPubBusItems entries).map fun it =>
        it.1 / (alphaLu.toModel - (fpPoly it.2).eval betaBus.toModel)).sum := by
  unfold computeSignedPubRat at h
  rcases Option.bind_eq_some_iff.mp h with ⟨accF, hloop, hret⟩
  injection hret with hr; subst hr
  rw [← Array.forIn_toList] at hloop
  have hgo : ∀ (ls : List SignedPubEntry) (acc0 acc1 : GoldilocksExt5),
      forIn (m := Option) ls acc0 (fun e acc => do
        if e.mult != 0 then
          let fp := busFingerprint betaBus e.tag e.vals
          let den := alphaLu.sub fp
          if den == GoldilocksExt5.zero then failure
          pure (ForInStep.yield (acc.add ((ext5OfInt e.mult).mul den.inv)))
        else pure (ForInStep.yield acc)) = some acc1 →
      (∀ it ∈ (ls.filter fun e => e.mult != 0).map (fun e =>
          (-(e.mult : Fp5Model), (e.tag : Fp5Model) :: e.vals.map GoldilocksExt5.toModel)),
        alphaLu.toModel - (fpPoly it.2).eval betaBus.toModel ≠ 0) ∧
      acc1.toModel = acc0.toModel -
        (((ls.filter fun e => e.mult != 0).map fun e =>
          (-(e.mult : Fp5Model), (e.tag : Fp5Model) :: e.vals.map GoldilocksExt5.toModel)).map
          fun it => it.1 / (alphaLu.toModel - (fpPoly it.2).eval betaBus.toModel)).sum := by
    intro ls
    induction ls with
    | nil =>
      intro acc0 acc1 hl
      simp only [List.forIn_nil, pure, Option.some.injEq] at hl
      subst hl; exact ⟨fun _ hm => by simp at hm, by simp⟩
    | cons e rest ih =>
      intro acc0 acc1 hl
      rw [List.forIn_cons] at hl
      rcases Option.bind_eq_some_iff.mp hl with ⟨step, hstep, hrest⟩
      by_cases hm : e.mult != 0
      · simp only [hm, ↓reduceIte] at hstep
        by_cases hden : alphaLu.sub (busFingerprint betaBus e.tag e.vals) == GoldilocksExt5.zero
        · simp only [hden, ↓reduceIte] at hstep; cases hstep
        simp only [hden, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq] at hstep
        subst hstep
        have hdenNe : alphaLu.sub (busFingerprint betaBus e.tag e.vals) ≠ GoldilocksExt5.zero := by
          simpa [beq_iff_eq] using hden
        have hdenM : (alphaLu.sub (busFingerprint betaBus e.tag e.vals)).toModel =
            alphaLu.toModel - (fpPoly ((e.tag : Fp5Model) :: e.vals.map GoldilocksExt5.toModel)).eval betaBus.toModel := by
          rw [ext5_toModel_sub, busFingerprint_toModel_eq_fpPoly]
        have hdenNeM : alphaLu.toModel -
            (fpPoly ((e.tag : Fp5Model) :: e.vals.map GoldilocksExt5.toModel)).eval betaBus.toModel ≠ 0 := by
          rw [← hdenM]; intro h0
          exact hdenNe (toModel_injective (h0.trans ext5_toModel_zero.symm))
        obtain ⟨hrestNe, hrestSum⟩ := ih _ acc1 hrest
        simp only [List.filter_cons, hm, ↓reduceIte, List.map_cons, List.sum_cons]
        refine ⟨?_, ?_⟩
        · intro it hit
          rcases List.mem_cons.mp hit with rfl | hmem
          · exact hdenNeM
          · exact hrestNe it hmem
        · have hinvM : (alphaLu.sub (busFingerprint betaBus e.tag e.vals)).inv.toModel =
              ((alphaLu.sub (busFingerprint betaBus e.tag e.vals)).toModel)⁻¹ :=
            GoldilocksExt5.toModel_inv _
          rw [hrestSum, ext5_toModel_add, ext5_toModel_mul, ext5OfInt_toModel, hinvM, hdenM]
          rw [neg_div, div_eq_mul_inv]
          ring
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq] at hstep
        subst hstep
        obtain ⟨hrestNe, hrestSum⟩ := ih acc0 acc1 hrest
        simp only [List.filter_cons, hm, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hrestNe, hrestSum⟩
  obtain ⟨hne, hsum⟩ := hgo entries.toList GoldilocksExt5.zero accF hloop
  refine ⟨hne, ?_⟩
  rw [hsum, ext5_toModel_zero, zero_sub, neg_neg]
  rfl

/-- Bad `alphaLu` LogUp challenge event (`≤ 2 * N / p^5`): bus is unbalanced, yet `(balPoly items).eval (C (-α)) = 0`. -/
def BadLogUpAlpha (items : List (Fp5Model × List Fp5Model)) (α : Fp5Model) : Prop :=
  ¬ Cryptix.CertiFRI.Stark.Model.Balanced items ∧ (balPoly items).eval (C (-α)) = 0

/-- Bad `betaBus` LogUp challenge event (`≤ 2 * N * L / p^5`): bus is unbalanced and `α` is good,
yet either some denominator vanishes or the rational sum vanishes at `β`. -/
def BadLogUpBeta (items : List (Fp5Model × List Fp5Model)) (α β : Fp5Model) : Prop :=
  ¬ Cryptix.CertiFRI.Stark.Model.Balanced items ∧
  (balPoly items).eval (C (-α)) ≠ 0 ∧
  ((∃ it ∈ items, α - (fpPoly it.2).eval β = 0) ∨
   (items.map fun it => it.1 / (α - (fpPoly it.2).eval β)).sum = 0)

theorem badLogUpAlpha_bound (items : List (Fp5Model × List Fp5Model)) {L : ℕ}
    (hL : ∀ it ∈ items, it.2.length ≤ L) :
    FractionLE (BadLogUpAlpha items) ((2 * items.length : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  by_cases hbal : Cryptix.CertiFRI.Stark.Model.Balanced items
  · refine ⟨∅, by positivity, fun _ h => False.elim (h.1 hbal)⟩
  · exact (gkr_logup_schwartz_zippel_sound items hL hbal).1.mono_left fun _ h => h.2

theorem badLogUpBeta_bound (items : List (Fp5Model × List Fp5Model)) {L : ℕ}
    (hL : ∀ it ∈ items, it.2.length ≤ L) (α : Fp5Model) :
    FractionLE (BadLogUpBeta items α) ((2 * items.length * L : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  by_cases hbal : Cryptix.CertiFRI.Stark.Model.Balanced items
  · refine ⟨∅, by positivity, fun _ h => False.elim (h.1 hbal)⟩
  · by_cases hα : (balPoly items).eval (C (-α)) = 0
    · refine ⟨∅, by positivity, fun _ h => False.elim (h.2.1 hα)⟩
    · exact ((gkr_logup_schwartz_zippel_sound items hL hbal).2 α hα).mono_left fun _ h => h.2.2

/-- **Unified GKR Root → Exact `Model.Balanced` Soundness Theorem (Transparent AND ZK!):**
Given ANY pure data-driven `traceItems` whose rational sum matches the leaf hypercube whenever
all item denominators are nonzero, `computeSignedPubRat = some pubRat`, `rootN = pubRat * rootD`,
and `¬ BadLogUpAlpha ∧ ¬ BadLogUpBeta`, proves **`Model.Balanced (traceItems ++ negSignedPubBusItems entries)`**
UNCONDITIONALLY (with ZERO `rootD ≠ 0` hypothesis needed for ZK)! -/
theorem gkr_root_implies_balanced {lGkr : ℕ}
    (leafN leafD : (Fin lGkr → Bool) → Fp5Model)
    (traceItems : List (Fp5Model × List Fp5Model))
    (entries : Array SignedPubEntry)
    (alphaLu betaBus pubRat : GoldilocksExt5)
    (hpubRat : computeSignedPubRat alphaLu betaBus entries = some pubRat)
    (hleaves : (∀ it ∈ traceItems, alphaLu.toModel - (fpPoly it.2).eval betaBus.toModel ≠ 0) →
      (∀ b : Fin lGkr → Bool, leafD b ≠ 0) ∧
      (∑ b : Fin lGkr → Bool, leafN b / leafD b) =
        (traceItems.map fun it => it.1 / (alphaLu.toModel - (fpPoly it.2).eval betaBus.toModel)).sum)
    (hroot : (gkrTreeRoot leafN leafD).1 = pubRat.toModel * (gkrTreeRoot leafN leafD).2)
    (hnoAlpha : ¬ BadLogUpAlpha (traceItems ++ negSignedPubBusItems entries) alphaLu.toModel)
    (hnoBeta : ¬ BadLogUpBeta (traceItems ++ negSignedPubBusItems entries) alphaLu.toModel betaBus.toModel) :
    Cryptix.CertiFRI.Stark.Model.Balanced (traceItems ++ negSignedPubBusItems entries) := by
  by_contra hunbal
  have hαNe : (balPoly (traceItems ++ negSignedPubBusItems entries)).eval (C (-alphaLu.toModel)) ≠ 0 :=
    fun h0 => hnoAlpha ⟨hunbal, h0⟩
  have htraceNe : ∀ it ∈ traceItems, alphaLu.toModel - (fpPoly it.2).eval betaBus.toModel ≠ 0 :=
    fun it hit h0 => hnoBeta ⟨hunbal, hαNe, Or.inl ⟨it, List.mem_append_left _ hit, h0⟩⟩
  obtain ⟨hleafDNe, hleafSum⟩ := hleaves htraceNe
  obtain ⟨hrootDNe, hrootSum⟩ := gkrTreeRoot_ratSum leafN leafD hleafDNe
  have htraceEqPub : (traceItems.map fun it =>
      it.1 / (alphaLu.toModel - (fpPoly it.2).eval betaBus.toModel)).sum = pubRat.toModel := by
    rw [← hleafSum, ← hrootSum, hroot, mul_div_cancel_right₀ _ hrootDNe]
  obtain ⟨_, hpubSum⟩ := computeSignedPubRat_toModel alphaLu betaBus entries pubRat hpubRat
  have hallZero : ((traceItems ++ negSignedPubBusItems entries).map fun it =>
      it.1 / (alphaLu.toModel - (fpPoly it.2).eval betaBus.toModel)).sum = 0 := by
    rw [List.map_append, List.sum_append, htraceEqPub, ← hpubSum]
    ring
  exact hnoBeta ⟨hunbal, hαNe, Or.inr hallZero⟩

/-! ## 7. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.gkrTreeRoot_ratSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gkrTreeRoot_ratSum

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.verifyGkrLogupTransparentWith_unpack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyGkrLogupTransparentWith_unpack

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.gkrTrans_extract_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gkrTrans_extract_root

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.verifyGkrLogupZkWith_unpack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyGkrLogupZkWith_unpack

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.gkrZk_extract_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gkrZk_extract_root

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.gkr_root_implies_balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gkr_root_implies_balanced

end Cryptix.CertiWHIR.Exec.TraceExtract
