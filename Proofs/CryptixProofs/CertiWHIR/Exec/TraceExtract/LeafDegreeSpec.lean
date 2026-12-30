import CryptixProofs.CertiWHIR.Exec.TraceExtract.AirDegreeSpec

/-!
# Boundary 1, Stage 1C-2: Exact `HasCoordDeg 4` Leaf Specifications for All `17` `CoreChipAir` v2 & `19` `WhirVerAir` Modes

Zero-`sorry`, zero-backtracking, zero-`interval_cases` coordinate-degree proofs for every
selector-multiplexed 16-leaf LogUp mode:
- Modes 1–4 (`s_G`, `s_B_init`, `s_B_fin`, `s_E`): selector degree `1`, leaf `(N, D)` degrees `(3, 3)` → product `≤ 4`.
- Modes 5–22 (`s_Lut`, `s_CpuAlu`, `s_CpuMemExt`, `s_CpuIo`, `s_Rom`, `s_Mem`, `s_M0..s_M3`,
  `d_merkle`, `whirVerDMerkle`, `d_pack`, `d_chain`, `d_pub`, `s_DagAuth`, `s_FsmMathA`,
  `s_FsmMathB`, `s_FsmMerkle`, `s_FsmCh`): selector degree `2`, leaf `(N, D)` degrees `(2, 2)` → product `≤ 4`.
- Top-level exports:
  * `evalCore16LogupLeaves_hasCoordDeg_four`
  * `evalWhirVer16LogupLeaves_hasCoordDeg_four`
-/

set_option autoImplicit false

noncomputable section

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open scoped BigOperators

section LeafCombinators

variable {n : ℕ}

private theorem d1_c (c : GoldilocksExt5) : HasDegE (n := n) 1 (fun _ => c) :=
  hasDegE_mono (Nat.zero_le 1) (hasDegE_const c)

private theorem d2_c (c : GoldilocksExt5) : HasDegE (n := n) 2 (fun _ => c) :=
  hasDegE_mono (Nat.zero_le 2) (hasDegE_const c)

private theorem d2_of_1 {f : (Fin n → Fp5Model) → GoldilocksExt5} (h : HasDegE 1 f) : HasDegE 2 f :=
  hasDegE_mono (by decide) h

private theorem leaf1_22 (alphaLu : GoldilocksExt5) {m fp : (Fin n → Fp5Model) → GoldilocksExt5}
    (hm : HasDegE 2 m) (hfp : HasDegE 2 fp) :
    HasLeafDeg 2 2 (fun x => leafOfOne alphaLu ⟨m x, fp x⟩) :=
  hasLeafDeg_one alphaLu hm hfp

private theorem leaf1_11_22 (alphaLu : GoldilocksExt5) {m fp : (Fin n → Fp5Model) → GoldilocksExt5}
    (hm : HasDegE 1 m) (hfp : HasDegE 1 fp) :
    HasLeafDeg 2 2 (fun x => leafOfOne alphaLu ⟨m x, fp x⟩) :=
  hasLeafDeg_mono (by decide) (by decide) (hasLeafDeg_one alphaLu hm hfp)

private theorem leaf1_11_33 (alphaLu : GoldilocksExt5) {m fp : (Fin n → Fp5Model) → GoldilocksExt5}
    (hm : HasDegE 1 m) (hfp : HasDegE 1 fp) :
    HasLeafDeg 3 3 (fun x => leafOfOne alphaLu ⟨m x, fp x⟩) :=
  hasLeafDeg_mono (by decide) (by decide) (hasLeafDeg_one alphaLu hm hfp)

private theorem leaf1_22_33 (alphaLu : GoldilocksExt5) {m fp : (Fin n → Fp5Model) → GoldilocksExt5}
    (hm : HasDegE 2 m) (hfp : HasDegE 2 fp) :
    HasLeafDeg 3 3 (fun x => leafOfOne alphaLu ⟨m x, fp x⟩) :=
  hasLeafDeg_mono (by decide) (by decide) (hasLeafDeg_one alphaLu hm hfp)

private theorem leaf2_11_22 (alphaLu : GoldilocksExt5)
    {m0 fp0 m1 fp1 : (Fin n → Fp5Model) → GoldilocksExt5}
    (hm0 : HasDegE 1 m0) (hfp0 : HasDegE 1 fp0) (hm1 : HasDegE 1 m1) (hfp1 : HasDegE 1 fp1) :
    HasLeafDeg 2 2 (fun x => leafOfTwo alphaLu ⟨m0 x, fp0 x⟩ ⟨m1 x, fp1 x⟩) :=
  hasLeafDeg_two alphaLu hm0 hfp0 hm1 hfp1

private theorem leaf2_11_33 (alphaLu : GoldilocksExt5)
    {m0 fp0 m1 fp1 : (Fin n → Fp5Model) → GoldilocksExt5}
    (hm0 : HasDegE 1 m0) (hfp0 : HasDegE 1 fp0) (hm1 : HasDegE 1 m1) (hfp1 : HasDegE 1 fp1) :
    HasLeafDeg 3 3 (fun x => leafOfTwo alphaLu ⟨m0 x, fp0 x⟩ ⟨m1 x, fp1 x⟩) :=
  hasLeafDeg_mono (by decide) (by decide) (hasLeafDeg_two alphaLu hm0 hfp0 hm1 hfp1)

private theorem leaf3_11_33 (alphaLu : GoldilocksExt5)
    {m0 fp0 m1 fp1 m2 fp2 : (Fin n → Fp5Model) → GoldilocksExt5}
    (hm0 : HasDegE 1 m0) (hfp0 : HasDegE 1 fp0)
    (hm1 : HasDegE 1 m1) (hfp1 : HasDegE 1 fp1)
    (hm2 : HasDegE 1 m2) (hfp2 : HasDegE 1 fp2) :
    HasLeafDeg 3 3 (fun x => leafOfThree alphaLu ⟨m0 x, fp0 x⟩ ⟨m1 x, fp1 x⟩ ⟨m2 x, fp2 x⟩) :=
  hasLeafDeg_three alphaLu hm0 hfp0 hm1 hfp1 hm2 hfp2

private theorem leaf2_bus (alphaLu : GoldilocksExt5)
    {i0 i1 : (Fin n → Fp5Model) → BusInteraction GoldilocksExt5}
    (h0 : HasDegE 1 (fun x => (i0 x).mult) ∧ HasDegE 1 (fun x => (i0 x).fp))
    (h1 : HasDegE 1 (fun x => (i1 x).mult) ∧ HasDegE 1 (fun x => (i1 x).fp)) :
    HasLeafDeg 3 3 (fun x => leafOfTwo alphaLu (i0 x) (i1 x)) :=
  leaf2_11_33 alphaLu h0.1 h0.2 h1.1 h1.2

private theorem leaf3_bus (alphaLu : GoldilocksExt5)
    {i0 i1 i2 : (Fin n → Fp5Model) → BusInteraction GoldilocksExt5}
    (h0 : HasDegE 1 (fun x => (i0 x).mult) ∧ HasDegE 1 (fun x => (i0 x).fp))
    (h1 : HasDegE 1 (fun x => (i1 x).mult) ∧ HasDegE 1 (fun x => (i1 x).fp))
    (h2 : HasDegE 1 (fun x => (i2 x).mult) ∧ HasDegE 1 (fun x => (i2 x).fp)) :
    HasLeafDeg 3 3 (fun x => leafOfThree alphaLu (i0 x) (i1 x) (i2 x)) :=
  leaf3_11_33 alphaLu h0.1 h0.2 h1.1 h1.2 h2.1 h2.2

private theorem hasLeaves16Deg_set12 {dN dD : ℕ}
    {arr : (Fin n → Fp5Model) → Array (GoldilocksExt5 × GoldilocksExt5)}
    {val : (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5}
    (harr : HasLeaves16Deg dN dD arr) (hval : HasLeafDeg dN dD val) :
    HasLeaves16Deg dN dD (fun x => (arr x).set! 12 (val x)) := by
  refine ⟨fun x => by rw [Array.size_set!, harr.1 x], fun j => ?_⟩
  by_cases hj12 : j.val = 12
  · have hget : ∀ x, ((arr x).set! 12 (val x))[j.val]! = val x := fun x => by
      have hsz : (arr x).size = 16 := harr.1 x
      rw [hj12, getElem!_pos _ _ (by rw [Array.size_set!, hsz]; decide)]
      exact Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds, hsz]; decide)
    simp_rw [hget]; exact hval
  · have hget : ∀ x, ((arr x).set! 12 (val x))[j.val]! = (arr x)[j.val]! := fun x => by
      have hsz : (arr x).size = 16 := harr.1 x
      have hj : j.val < (arr x).size := by rw [hsz]; exact j.isLt
      have hlt : j.val < ((arr x).set! 12 (val x)).size := by rw [Array.size_set!, hsz]; exact j.isLt
      rw [getElem!_pos ((arr x).set! 12 (val x)) j.val hlt, getElem!_pos (arr x) j.val hj]
      exact @Array.getElem_setIfInBounds_ne _ (arr x) 12 (val x) j.val hj (Ne.symm hj12)
    simp_rw [hget]; exact harr.2 j

-- Direct zero-backtracking `busFingerprint` wrappers for arities 1, 2, 3, 4, 5, 6, 7, 11, 16
private theorem fp1 {d : ℕ} (betaBus : GoldilocksExt5) (tag : ℕ)
    {f0 : (Fin n → Fp5Model) → GoldilocksExt5} (h0 : HasDegE d f0) :
    HasDegE d (fun x => busFingerprint betaBus tag [f0 x]) :=
  hasDegE_busFingerprint betaBus tag [f0] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; exact h0)

private theorem fp2 {d : ℕ} (betaBus : GoldilocksExt5) (tag : ℕ)
    {f0 f1 : (Fin n → Fp5Model) → GoldilocksExt5} (h0 : HasDegE d f0) (h1 : HasDegE d f1) :
    HasDegE d (fun x => busFingerprint betaBus tag [f0 x, f1 x]) :=
  hasDegE_busFingerprint betaBus tag [f0, f1] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl; exact h0; exact h1)

private theorem fp3 {d : ℕ} (betaBus : GoldilocksExt5) (tag : ℕ)
    {f0 f1 f2 : (Fin n → Fp5Model) → GoldilocksExt5}
    (h0 : HasDegE d f0) (h1 : HasDegE d f1) (h2 : HasDegE d f2) :
    HasDegE d (fun x => busFingerprint betaBus tag [f0 x, f1 x, f2 x]) :=
  hasDegE_busFingerprint betaBus tag [f0, f1, f2] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl; exact h0; exact h1; exact h2)

private theorem fp4 {d : ℕ} (betaBus : GoldilocksExt5) (tag : ℕ)
    {f0 f1 f2 f3 : (Fin n → Fp5Model) → GoldilocksExt5}
    (h0 : HasDegE d f0) (h1 : HasDegE d f1) (h2 : HasDegE d f2) (h3 : HasDegE d f3) :
    HasDegE d (fun x => busFingerprint betaBus tag [f0 x, f1 x, f2 x, f3 x]) :=
  hasDegE_busFingerprint betaBus tag [f0, f1, f2, f3] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl; exact h0; exact h1; exact h2; exact h3)

private theorem fp5 {d : ℕ} (betaBus : GoldilocksExt5) (tag : ℕ)
    {f0 f1 f2 f3 f4 : (Fin n → Fp5Model) → GoldilocksExt5}
    (h0 : HasDegE d f0) (h1 : HasDegE d f1) (h2 : HasDegE d f2) (h3 : HasDegE d f3) (h4 : HasDegE d f4) :
    HasDegE d (fun x => busFingerprint betaBus tag [f0 x, f1 x, f2 x, f3 x, f4 x]) :=
  hasDegE_busFingerprint betaBus tag [f0, f1, f2, f3, f4] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl; exact h0; exact h1; exact h2; exact h3; exact h4)

private theorem fp6 {d : ℕ} (betaBus : GoldilocksExt5) (tag : ℕ)
    {f0 f1 f2 f3 f4 f5 : (Fin n → Fp5Model) → GoldilocksExt5}
    (h0 : HasDegE d f0) (h1 : HasDegE d f1) (h2 : HasDegE d f2) (h3 : HasDegE d f3)
    (h4 : HasDegE d f4) (h5 : HasDegE d f5) :
    HasDegE d (fun x => busFingerprint betaBus tag [f0 x, f1 x, f2 x, f3 x, f4 x, f5 x]) :=
  hasDegE_busFingerprint betaBus tag [f0, f1, f2, f3, f4, f5] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl; exact h0; exact h1; exact h2; exact h3; exact h4; exact h5)

private theorem fp7 {d : ℕ} (betaBus : GoldilocksExt5) (tag : ℕ)
    {f0 f1 f2 f3 f4 f5 f6 : (Fin n → Fp5Model) → GoldilocksExt5}
    (h0 : HasDegE d f0) (h1 : HasDegE d f1) (h2 : HasDegE d f2) (h3 : HasDegE d f3)
    (h4 : HasDegE d f4) (h5 : HasDegE d f5) (h6 : HasDegE d f6) :
    HasDegE d (fun x => busFingerprint betaBus tag [f0 x, f1 x, f2 x, f3 x, f4 x, f5 x, f6 x]) :=
  hasDegE_busFingerprint betaBus tag [f0, f1, f2, f3, f4, f5, f6] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exact h0; exact h1; exact h2; exact h3; exact h4; exact h5; exact h6)

private theorem fp11 {d : ℕ} (betaBus : GoldilocksExt5) (tag : ℕ)
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 : (Fin n → Fp5Model) → GoldilocksExt5}
    (h0 : HasDegE d f0) (h1 : HasDegE d f1) (h2 : HasDegE d f2) (h3 : HasDegE d f3)
    (h4 : HasDegE d f4) (h5 : HasDegE d f5) (h6 : HasDegE d f6) (h7 : HasDegE d f7)
    (h8 : HasDegE d f8) (h9 : HasDegE d f9) (h10 : HasDegE d f10) :
    HasDegE d (fun x => busFingerprint betaBus tag
      [f0 x, f1 x, f2 x, f3 x, f4 x, f5 x, f6 x, f7 x, f8 x, f9 x, f10 x]) :=
  hasDegE_busFingerprint betaBus tag [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10)

private theorem fp16 {d : ℕ} (betaBus : GoldilocksExt5) (tag : ℕ)
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : (Fin n → Fp5Model) → GoldilocksExt5}
    (h0 : HasDegE d f0) (h1 : HasDegE d f1) (h2 : HasDegE d f2) (h3 : HasDegE d f3)
    (h4 : HasDegE d f4) (h5 : HasDegE d f5) (h6 : HasDegE d f6) (h7 : HasDegE d f7)
    (h8 : HasDegE d f8) (h9 : HasDegE d f9) (h10 : HasDegE d f10) (h11 : HasDegE d f11)
    (h12 : HasDegE d f12) (h13 : HasDegE d f13) (h14 : HasDegE d f14) (h15 : HasDegE d f15) :
    HasDegE d (fun x => busFingerprint betaBus tag
      [f0 x, f1 x, f2 x, f3 x, f4 x, f5 x, f6 x, f7 x,
       f8 x, f9 x, f10 x, f11 x, f12 x, f13 x, f14 x, f15 x]) :=
  hasDegE_busFingerprint betaBus tag
    [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact h14
    · exact h15)

-- Zero-backtracking literal array constructors (`#[f0 x, ...]`)
private theorem arr1 {dN dD : ℕ} {f0 : (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5}
    (h0 : HasLeafDeg dN dD f0) : HasArrDeg dN dD (fun x => #[f0 x]) 1 :=
  hasArrDeg_toArray [f0] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; exact h0)

private theorem arr2 {dN dD : ℕ} {f0 f1 : (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5}
    (h0 : HasLeafDeg dN dD f0) (h1 : HasLeafDeg dN dD f1) : HasArrDeg dN dD (fun x => #[f0 x, f1 x]) 2 :=
  hasArrDeg_toArray [f0, f1] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl; exact h0; exact h1)

private theorem arr3 {dN dD : ℕ} {f0 f1 f2 : (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5}
    (h0 : HasLeafDeg dN dD f0) (h1 : HasLeafDeg dN dD f1) (h2 : HasLeafDeg dN dD f2) :
    HasArrDeg dN dD (fun x => #[f0 x, f1 x, f2 x]) 3 :=
  hasArrDeg_toArray [f0, f1, f2] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl; exact h0; exact h1; exact h2)

private theorem arr4 {dN dD : ℕ} {f0 f1 f2 f3 : (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5}
    (h0 : HasLeafDeg dN dD f0) (h1 : HasLeafDeg dN dD f1)
    (h2 : HasLeafDeg dN dD f2) (h3 : HasLeafDeg dN dD f3) :
    HasArrDeg dN dD (fun x => #[f0 x, f1 x, f2 x, f3 x]) 4 :=
  hasArrDeg_toArray [f0, f1, f2, f3] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl; exact h0; exact h1; exact h2; exact h3)

private theorem arr5 {dN dD : ℕ} {f0 f1 f2 f3 f4 : (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5}
    (h0 : HasLeafDeg dN dD f0) (h1 : HasLeafDeg dN dD f1) (h2 : HasLeafDeg dN dD f2)
    (h3 : HasLeafDeg dN dD f3) (h4 : HasLeafDeg dN dD f4) :
    HasArrDeg dN dD (fun x => #[f0 x, f1 x, f2 x, f3 x, f4 x]) 5 :=
  hasArrDeg_toArray [f0, f1, f2, f3, f4] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl; exact h0; exact h1; exact h2; exact h3; exact h4)

private theorem arr8 {dN dD : ℕ}
    {f0 f1 f2 f3 f4 f5 f6 f7 : (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5}
    (h0 : HasLeafDeg dN dD f0) (h1 : HasLeafDeg dN dD f1) (h2 : HasLeafDeg dN dD f2) (h3 : HasLeafDeg dN dD f3)
    (h4 : HasLeafDeg dN dD f4) (h5 : HasLeafDeg dN dD f5) (h6 : HasLeafDeg dN dD f6) (h7 : HasLeafDeg dN dD f7) :
    HasArrDeg dN dD (fun x => #[f0 x, f1 x, f2 x, f3 x, f4 x, f5 x, f6 x, f7 x]) 8 :=
  hasArrDeg_toArray [f0, f1, f2, f3, f4, f5, f6, f7] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7)

private theorem arr12 {dN dD : ℕ}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 : (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5}
    (h0 : HasLeafDeg dN dD f0) (h1 : HasLeafDeg dN dD f1) (h2 : HasLeafDeg dN dD f2) (h3 : HasLeafDeg dN dD f3)
    (h4 : HasLeafDeg dN dD f4) (h5 : HasLeafDeg dN dD f5) (h6 : HasLeafDeg dN dD f6) (h7 : HasLeafDeg dN dD f7)
    (h8 : HasLeafDeg dN dD f8) (h9 : HasLeafDeg dN dD f9) (h10 : HasLeafDeg dN dD f10) (h11 : HasLeafDeg dN dD f11) :
    HasArrDeg dN dD (fun x => #[f0 x, f1 x, f2 x, f3 x, f4 x, f5 x, f6 x, f7 x, f8 x, f9 x, f10 x, f11 x]) 12 :=
  hasArrDeg_toArray [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11)

private theorem bus2 {dM dF : ℕ} {f0 f1 : (Fin n → Fp5Model) → BusInteraction GoldilocksExt5}
    (h0 : HasDegE dM (fun x => (f0 x).mult) ∧ HasDegE dF (fun x => (f0 x).fp))
    (h1 : HasDegE dM (fun x => (f1 x).mult) ∧ HasDegE dF (fun x => (f1 x).fp)) :
    HasBusArrDeg dM dF (fun x => #[f0 x, f1 x]) 2 :=
  hasBusArrDeg_toArray [f0, f1] (by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl; exact h0; exact h1)

private theorem pack34_hasLeaves16Deg (alphaLu : GoldilocksExt5)
    {xs : (Fin n → Fp5Model) → Array (BusInteraction GoldilocksExt5)}
    (hxs : HasBusArrDeg 1 1 xs 34) :
    HasLeaves16Deg 3 3 (fun x =>
      let pairs := Array.ofFn (n := 13) fun j =>
        leafOfTwo alphaLu (xs x)[2 * j.val]! (xs x)[2 * j.val + 1]!
      let l13 := leafOfThree alphaLu (xs x)[26]! (xs x)[27]! (xs x)[28]!
      let l14 := leafOfThree alphaLu (xs x)[29]! (xs x)[30]! (xs x)[31]!
      let l15 := leafOfTwo alphaLu (xs x)[32]! (xs x)[33]!
      pairs ++ #[l13, l14, l15]) :=
  hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_ofFn _ fun j =>
        leaf2_bus alphaLu (hxs.2 ⟨2 * j.val, by omega⟩) (hxs.2 ⟨2 * j.val + 1, by omega⟩))
      (arr3
        (leaf3_bus alphaLu (hxs.2 ⟨26, by decide⟩) (hxs.2 ⟨27, by decide⟩) (hxs.2 ⟨28, by decide⟩))
        (leaf3_bus alphaLu (hxs.2 ⟨29, by decide⟩) (hxs.2 ⟨30, by decide⟩) (hxs.2 ⟨31, by decide⟩))
        (leaf2_bus alphaLu (hxs.2 ⟨32, by decide⟩) (hxs.2 ⟨33, by decide⟩)))

private theorem pack32_plus1_hasLeaves16Deg (alphaLu : GoldilocksExt5)
    {xs : (Fin n → Fp5Model) → Array (BusInteraction GoldilocksExt5)}
    {l15 : (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5}
    (hxs : HasBusArrDeg 1 1 xs 32) (hl15 : HasLeafDeg 3 3 l15) :
    HasLeaves16Deg 3 3 (fun x =>
      let pairs := Array.ofFn (n := 13) fun j =>
        leafOfTwo alphaLu (xs x)[2 * j.val]! (xs x)[2 * j.val + 1]!
      let l13 := leafOfThree alphaLu (xs x)[26]! (xs x)[27]! (xs x)[28]!
      let l14 := leafOfThree alphaLu (xs x)[29]! (xs x)[30]! (xs x)[31]!
      pairs ++ #[l13, l14, l15 x]) :=
  hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_ofFn _ fun j =>
        leaf2_bus alphaLu (hxs.2 ⟨2 * j.val, by omega⟩) (hxs.2 ⟨2 * j.val + 1, by omega⟩))
      (arr3
        (leaf3_bus alphaLu (hxs.2 ⟨26, by decide⟩) (hxs.2 ⟨27, by decide⟩) (hxs.2 ⟨28, by decide⟩))
        (leaf3_bus alphaLu (hxs.2 ⟨29, by decide⟩) (hxs.2 ⟨30, by decide⟩) (hxs.2 ⟨31, by decide⟩))
        hl15)

end LeafCombinators

section AllModes

variable {n mHi : ℕ}
variable (alphaLu betaBus : GoldilocksExt5)
variable (xHi : (Fin n → Fp5Model) → Array GoldilocksExt5)
variable (w : (Fin n → Fp5Model) → MacroRow GoldilocksExt5)
variable (sIn : (Fin n → Fp5Model) → ShiftIn GoldilocksExt5)

/-! ## 1. Modes 1–4: Top-Level `s_G`, `s_B_init`, `s_B_fin`, `s_E` (Leaves `(3, 3)`) -/

theorem gCallLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 3 3 (fun x => gCallLeaves alphaLu betaBus (xHi x) (w x) (sIn x)) := by
  have hcLo1 : HasDegE 1 (fun x => (computeGCarries inv2_32Ext5 (w x) (sIn x)).cLo1) := by
    unfold computeGCarries
    exact hasDegE_mul_const _ (hasDegE_sub' (hasDegE_add' (hasDegE_add'
      (hasDegE_lo32 h.hsA) (hasDegE_lo32 h.hsB)) (h.hw 0 16)) (hasDegE_lo32 fun _ => h.hw 0 _))
  have hcHi1 : HasDegE 1 (fun x => (computeGCarries inv2_32Ext5 (w x) (sIn x)).cHi1) := by
    unfold computeGCarries
    exact hasDegE_mul_const _ (hasDegE_sub' (hasDegE_add' (hasDegE_add' (hasDegE_add'
      (hasDegE_hi32 h.hsA) (hasDegE_hi32 h.hsB)) (h.hw 0 17)) hcLo1) (hasDegE_hi32 fun _ => h.hw 0 _))
  have hcLo3 : HasDegE 1 (fun x => (computeGCarries inv2_32Ext5 (w x) (sIn x)).cLo3) := by
    unfold computeGCarries
    exact hasDegE_mul_const _ (hasDegE_sub' (hasDegE_add' (hasDegE_add'
      (hasDegE_lo32 fun _ => h.hw 0 _) (hasDegE_lo32 fun _ => h.hw 1 _)) (h.hw 0 18))
      (hasDegE_lo32 fun _ => h.hw 2 _))
  have hcHi3 : HasDegE 1 (fun x => (computeGCarries inv2_32Ext5 (w x) (sIn x)).cHi3) := by
    unfold computeGCarries
    exact hasDegE_mul_const _ (hasDegE_sub' (hasDegE_add' (hasDegE_add' (hasDegE_add'
      (hasDegE_hi32 fun _ => h.hw 0 _) (hasDegE_hi32 fun _ => h.hw 1 _)) (h.hw 0 19)) hcLo3)
      (hasDegE_hi32 fun _ => h.hw 2 _))
  have hgSplit : ∀ j : Fin 8, HasDegE 1 (fun x => gSplitT (w x) j) := fun j => by
    unfold gSplitT; split_ifs <;> exact h.hw _ _
  have hxs : HasBusArrDeg 1 1 (fun x => gCallInteractions betaBus (xHi x) (w x) (sIn x)) 34 := by
    unfold gCallInteractions
    exact hasBusArrDeg_congr_len (by decide) <|
      hasBusArrDeg_append
        (hasBusArrDeg_append
          (hasBusArrDeg_append
            (hasBusArrDeg_append
              (hasBusArrDeg_ofFn _ fun j => ⟨d1_c _, fp3 betaBus tagXor (h.hsD j) (h.hw 0 _) (h.hw 0 _)⟩)
              (hasBusArrDeg_ofFn _ fun j => ⟨d1_c _, fp3 betaBus tagXor (h.hsB j) (h.hw 1 _) (h.hw 1 _)⟩))
            (hasBusArrDeg_ofFn _ fun j => ⟨d1_c _, fp3 betaBus tagXor (h.hw 0 _) (h.hw 2 _) (h.hw 3 _)⟩))
          (hasBusArrDeg_ofFn _ fun j => ⟨d1_c _, fp3 betaBus tagXor (h.hw 1 _) (h.hw 2 _)
            (hasDegE_add (hasDegE_mul_const _ (hasDegE_sub (h.hw 3 _) (hgSplit _)))
              (hasDegE_const_mul _ (hgSplit j)))⟩))
        (bus2
          ⟨d1_c _, fp4 betaBus tagCarry4 hcLo1 hcHi1 hcLo3 hcHi3⟩
          ⟨d1_c _, fp6 betaBus tagMsgPair (halfRoundOfBits_hasDegE_one xHi h.hxHi)
            (laneOfBits_hasDegE_one xHi h.hxHi) (h.hw 0 16) (h.hw 0 17) (h.hw 0 18) (h.hw 0 19)⟩)
  unfold gCallLeaves
  exact pack34_hasLeaves16Deg alphaLu hxs

theorem b2InitLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 3 3 (fun x => b2InitLeaves alphaLu betaBus (xHi x) (w x)) := by
  have htLo32 : HasDegE 1 (fun x => b2InitTLo32 (w x)) := by
    unfold b2InitTLo32
    exact hasDegE_add' (hasDegE_add' (hasDegE_add' (h.hw 0 0) (hasDegE_const_mul _ (h.hw 0 1)))
      (hasDegE_const_mul _ (h.hw 0 2))) (hasDegE_const_mul _ (h.hw 0 3))
  have hhInit := halfRoundOfBits_hasDegE_one xHi h.hxHi
  have hlane := laneOfBits_hasDegE_one xHi h.hxHi
  have hlaneP1 := laneRotP1OfBits_hasDegE_one xHi h.hxHi
  have heL1 := eqLane_hasDegE_one xHi h.hxHi ⟨1, by decide⟩
  unfold b2InitLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (hasArrDeg_append
          (hasArrDeg_ofFn _ fun _ =>
            leaf2_11_33 alphaLu (d1_c _) (fp3 betaBus tagXor (h.hw 2 _) (d1_c _) (h.hw 2 _))
                                (d1_c _) (fp3 betaBus tagXor (h.hw 2 _) (d1_c _) (h.hw 2 _)))
          (hasArrDeg_ofFn _ fun _ =>
            leaf1_11_33 alphaLu heL1 (fp3 betaBus tagXor (d1_c _) (h.hw 0 _) (h.hw 3 _))))
        (arr2
          (leaf2_11_33 alphaLu
            (d1_c _) (fp7 betaBus tagB2In hhInit hlane (d1_c _)
              (hasDegE_lo32 fun _ => h.hw 2 _) (hasDegE_hi32 fun _ => h.hw 2 _) htLo32 (h.hw 0 4))
            (d1_c _) (fp7 betaBus tagB2In hhInit hlaneP1 (d1_c _)
              (hasDegE_lo32 fun _ => h.hw 3 _) (hasDegE_hi32 fun _ => h.hw 3 _) htLo32 (h.hw 0 4)))
          (leaf2_11_33 alphaLu
            (d1_c _) (fp5 betaBus tagB2HCarry hhInit hlane (d1_c _)
              (hasDegE_lo32 fun _ => h.hw 2 _) (hasDegE_hi32 fun _ => h.hw 2 _))
            (d1_c _) (fp5 betaBus tagB2HCarry hhInit hlaneP1 (d1_c _)
              (hasDegE_lo32 fun _ => h.hw 3 _) (hasDegE_hi32 fun _ => h.hw 3 _)))))
      (hasArrDeg_replicate_empty 6)

theorem b2FinLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 3 3 (fun x => b2FinLeaves alphaLu betaBus (xHi x) (w x) (sIn x)) := by
  have hhInit : HasDegE 1 (fun x => (halfRoundOfBits (xHi x)).sub (ext5OfNat 25)) :=
    hasDegE_sub (halfRoundOfBits_hasDegE_one xHi h.hxHi) (d1_c _)
  have hlane := laneOfBits_hasDegE_one xHi h.hxHi
  let allXorsF (x : Fin n → Fp5Model) : Array (BusInteraction GoldilocksExt5) :=
    (Array.ofFn (n := 8) fun j => ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [(sIn x).aIn j, (sIn x).cIn j, b2FinT0 (w x) j]⟩) ++
    (Array.ofFn (n := 8) fun j => ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [(sIn x).bIn j, (sIn x).dIn j, b2FinT1 (w x) j]⟩) ++
    (Array.ofFn (n := 8) fun j => ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [b2FinHInLo (w x) j, b2FinT0 (w x) j, b2FinHOutLo (w x) j]⟩) ++
    (Array.ofFn (n := 8) fun j => ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [b2FinHInHi (w x) j, b2FinT1 (w x) j, b2FinHOutHi (w x) j]⟩)
  have hxors : HasBusArrDeg 1 1 allXorsF 32 :=
    hasBusArrDeg_congr_len (by decide) <|
      hasBusArrDeg_append
        (hasBusArrDeg_append
          (hasBusArrDeg_append
            (hasBusArrDeg_ofFn _ fun j => ⟨d1_c _, fp3 betaBus tagXor (h.hsA j) (h.hsC j) (h.hw 0 _)⟩)
            (hasBusArrDeg_ofFn _ fun j => ⟨d1_c _, fp3 betaBus tagXor (h.hsB j) (h.hsD j) (h.hw 1 _)⟩))
          (hasBusArrDeg_ofFn _ fun _ => ⟨d1_c _, fp3 betaBus tagXor (h.hw 0 _) (h.hw 0 _) (h.hw 2 _)⟩))
        (hasBusArrDeg_ofFn _ fun _ => ⟨d1_c _, fp3 betaBus tagXor (h.hw 1 _) (h.hw 1 _) (h.hw 3 _)⟩)
  unfold b2FinLeaves
  exact pack32_plus1_hasLeaves16Deg alphaLu hxors
    (leaf3_11_33 alphaLu
      (d1_c _) (fp5 betaBus tagB2HCarry hhInit hlane (d1_c _)
        (hasDegE_lo32 fun _ => h.hw 0 _) (hasDegE_hi32 fun _ => h.hw 0 _))
      (d1_c _) (fp5 betaBus tagB2HCarry hhInit hlane (d1_c _)
        (hasDegE_lo32 fun _ => h.hw 1 _) (hasDegE_hi32 fun _ => h.hw 1 _))
      (hasDegE_neg (h.hw 0 17)) (fp6 betaBus tagB2Out hhInit hlane
        (hasDegE_lo32 fun _ => h.hw 2 _) (hasDegE_hi32 fun _ => h.hw 2 _)
        (hasDegE_lo32 fun _ => h.hw 3 _) (hasDegE_hi32 fun _ => h.hw 3 _)))

theorem ext5DagLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 3 3 (fun x => ext5DagLeaves alphaLu betaBus (w x)) := by
  have hinvM : HasDegE 1 (fun x => ext5InvMode (w x)) := h.hw 3 15
  have hnorm : HasDegE 1 (fun x => GoldilocksExt5.one.sub (ext5InvMode (w x))) :=
    hasDegE_sub (d1_c _) hinvM
  have hov : ∀ r : Fin 5, HasDegE 2 (fun x =>
      ((GoldilocksExt5.one.sub (ext5InvMode (w x))).mul (w x 0 ⟨15 + r.val, by omega⟩)).add
      ((ext5InvMode (w x)).mul (w x 0 ⟨5 + r.val, by omega⟩))) := fun _ =>
    hasDegE_add (hasDegE_mul hnorm (h.hw 0 _)) (hasDegE_mul hinvM (h.hw 0 _))
  have hbankK : ∀ (k : Fin 2),
      let bk : Fin 4 := ⟨k.val + 1, by omega⟩
      HasArrDeg 3 3 (fun x =>
        #[ leafOfTwo alphaLu
             ⟨GoldilocksExt5.one.sub (ext5InvMode (w x)),
              busFingerprint betaBus tagExt5Bus [w x 3 ⟨4 + k.val, by omega⟩, w x bk 0, w x bk 1, w x bk 2, w x bk 3, w x bk 4]⟩
             ⟨GoldilocksExt5.one.sub (ext5InvMode (w x)),
              busFingerprint betaBus tagExt5Bus [w x 3 ⟨7 + k.val, by omega⟩, w x bk 5, w x bk 6, w x bk 7, w x bk 8, w x bk 9]⟩,
           leafOfTwo alphaLu
             ⟨GoldilocksExt5.one.sub (ext5InvMode (w x)),
              busFingerprint betaBus tagExt5Bus [w x 3 ⟨10 + k.val, by omega⟩, w x bk 10, w x bk 11, w x bk 12, w x bk 13, w x bk 14]⟩
             ⟨((GoldilocksExt5.one.sub (ext5InvMode (w x))).mul (w x 3 ⟨k.val + 1, by omega⟩)).neg,
              busFingerprint betaBus tagExt5Bus [w x 3 ⟨13 + k.val, by omega⟩, w x bk 15, w x bk 16, w x bk 17, w x bk 18, w x bk 19]⟩ ]) 2 := by
    intro k
    exact arr2
      (leaf2_11_33 alphaLu
        hnorm (fp6 betaBus tagExt5Bus (h.hw 3 _) (h.hw _ 0) (h.hw _ 1) (h.hw _ 2) (h.hw _ 3) (h.hw _ 4))
        hnorm (fp6 betaBus tagExt5Bus (h.hw 3 _) (h.hw _ 5) (h.hw _ 6) (h.hw _ 7) (h.hw _ 8) (h.hw _ 9)))
      (hasLeafDeg_mono (by decide) (by decide) (hasLeafDeg_two alphaLu
        hnorm (fp6 betaBus tagExt5Bus (h.hw 3 _) (h.hw _ 10) (h.hw _ 11) (h.hw _ 12) (h.hw _ 13) (h.hw _ 14))
        (hasDegE_neg (hasDegE_mul hnorm (h.hw 3 _)))
        (fp6 betaBus tagExt5Bus (h.hw 3 _) (h.hw _ 15) (h.hw _ 16) (h.hw _ 17) (h.hw _ 18) (h.hw _ 19))))
  unfold ext5DagLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (hasArrDeg_append
          (hasArrDeg_append
            (arr2
              (leaf2_11_33 alphaLu
                (d1_c _) (fp6 betaBus tagExt5Bus (h.hw 3 3) (h.hw 0 0) (h.hw 0 1) (h.hw 0 2) (h.hw 0 3) (h.hw 0 4))
                hnorm (fp6 betaBus tagExt5Bus (h.hw 3 6) (h.hw 0 5) (h.hw 0 6) (h.hw 0 7) (h.hw 0 8) (h.hw 0 9)))
              (hasLeafDeg_mono (by decide) (by decide) (hasLeafDeg_two alphaLu
                hnorm (fp6 betaBus tagExt5Bus (h.hw 3 9) (h.hw 0 10) (h.hw 0 11) (h.hw 0 12) (h.hw 0 13) (h.hw 0 14))
                (hasDegE_neg (h.hw 3 0))
                (fp6 betaBus tagExt5Bus (d2_of_1 (h.hw 3 12)) (hov 0) (hov 1) (hov 2) (hov 3) (hov 4)))))
            (hbankK 0))
          (hbankK 1))
        (arr3
          (leaf1_22_33 alphaLu (d2_c _)
            (fp4 betaBus tagDagOp (d2_of_1 (h.hw 3 3)) (hasDegE_mul hnorm (h.hw 3 6))
              (hasDegE_add (hasDegE_mul hnorm (h.hw 3 9)) (d2_of_1 (hasDegE_mul_const _ hinvM)))
              (d2_of_1 (h.hw 3 12))))
          (leaf1_11_33 alphaLu hnorm (fp4 betaBus tagDagOp (h.hw 3 4) (h.hw 3 7) (h.hw 3 10) (h.hw 3 13)))
          (leaf1_11_33 alphaLu hnorm (fp4 betaBus tagDagOp (h.hw 3 5) (h.hw 3 8) (h.hw 3 11) (h.hw 3 14)))))
      (hasArrDeg_replicate_empty 7)

/-! ## 2. Modes 5–22: All `s_T` Sub-Modes (Leaves `(2, 2)`) -/

theorem tableLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => tableLeaves alphaLu betaBus (xHi x) (w x)) := by
  have hxor : ∀ k : Fin 16,
      HasDegE 1 (fun x => (w x 0 ⟨k.val, by omega⟩).neg) ∧
      HasDegE 1 (fun x => let t := xorLutTriple (xHi x) k; busFingerprint betaBus tagXor [t.1, t.2.1, t.2.2]) := by
    intro k
    have ht := xorLutTriple_hasDegE_one xHi h.hxHi k
    exact ⟨hasDegE_neg (h.hw 0 _), fp3 betaBus tagXor ht.1 ht.2.1 ht.2.2⟩
  have hdom := domH0LutTuple_hasDegE_one xHi h.hxHi
  unfold tableLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_ofFn _ fun j =>
        leaf1_11_22 alphaLu (hxor ⟨j.val, by omega⟩).1 (hxor ⟨j.val, by omega⟩).2)
      (arr2
        (leaf2_11_22 alphaLu (hxor ⟨14, by decide⟩).1 (hxor ⟨14, by decide⟩).2
          (hasDegE_neg (h.hw 1 9))
          (fp6 betaBus tagV7Circ (d1_c _) hdom.1 hdom.2.1 hdom.2.2.1 hdom.2.2.2.1 hdom.2.2.2.2))
        (leaf2_11_22 alphaLu (hxor ⟨15, by decide⟩).1 (hxor ⟨15, by decide⟩).2
          (hasDegE_neg (h.hw 1 8))
          (fp4 betaBus tagCarry4 (hasDegE_add (h.hw 1 0) (h.hw 1 1))
            (hasDegE_add (h.hw 1 2) (h.hw 1 3)) (hasDegE_add (h.hw 1 4) (h.hw 1 5))
            (hasDegE_add (h.hw 1 6) (h.hw 1 7)))))

theorem whirVerTableLeaves_hasLeaves16Deg (phaseTable : Array PhaseEntry)
    (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => whirVerTableLeaves alphaLu betaBus (xHi x) phaseTable (w x)) := by
  have hbase := tableLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h
  have hxt := xorLutTriple_hasDegE_one xHi h.hxHi ⟨12, by decide⟩
  have hph := phaseProgLutTuple_hasDegE_one xHi h.hxHi phaseTable
  have hrew : (fun x => whirVerTableLeaves alphaLu betaBus (xHi x) phaseTable (w x)) =
      (fun x => (tableLeaves alphaLu betaBus (xHi x) (w x)).set! 12
        (leafOfTwo alphaLu
          ⟨(w x 0 12).neg, busFingerprint betaBus tagXor
            [(xorLutTriple (xHi x) ⟨12, by decide⟩).1,
             (xorLutTriple (xHi x) ⟨12, by decide⟩).2.1,
             (xorLutTriple (xHi x) ⟨12, by decide⟩).2.2]⟩
          ⟨(w x 1 11).neg, busFingerprint betaBus tagPhaseCfg
            [(phaseProgLutTuple (xHi x) phaseTable).1,
             (phaseProgLutTuple (xHi x) phaseTable).2.1,
             (phaseProgLutTuple (xHi x) phaseTable).2.2.1,
             (phaseProgLutTuple (xHi x) phaseTable).2.2.2.1,
             (phaseProgLutTuple (xHi x) phaseTable).2.2.2.2.1,
             (phaseProgLutTuple (xHi x) phaseTable).2.2.2.2.2]⟩)) := by
    funext x
    unfold whirVerTableLeaves
    generalize xorLutTriple (xHi x) ⟨12, by decide⟩ = t3
    generalize phaseProgLutTuple (xHi x) phaseTable = t6
    rcases t3 with ⟨a1, a2, a3⟩
    rcases t6 with ⟨b1, b2, b3, b4, b5, b6⟩
    rfl
  rw [hrew]
  exact hasLeaves16Deg_set12 hbase <|
    leaf2_11_22 alphaLu
      (hasDegE_neg (h.hw 0 12)) (fp3 betaBus tagXor hxt.1 hxt.2.1 hxt.2.2)
      (hasDegE_neg (h.hw 1 11))
      (fp6 betaBus tagPhaseCfg hph.1 hph.2.1 hph.2.2.1 hph.2.2.2.1 hph.2.2.2.2.1 hph.2.2.2.2.2)

private theorem cpuSharedLeaves_hasArrDeg (h : OuterInputsDeg1 xHi w sIn mHi)
    {eCur eNext : (Fin n → Fp5Model) → Fin 5 → GoldilocksExt5}
    (heC : ∀ k, HasDegE 1 (fun x => eCur x k)) (heN : ∀ k, HasDegE 1 (fun x => eNext x k)) :
    HasArrDeg 2 2 (fun x => cpuSharedLeaves alphaLu betaBus (w x) (eCur x) (eNext x)) 3 := by
  unfold cpuSharedLeaves
  exact arr3
    (leaf2_11_22 alphaLu
      (d1_c _) (fp11 betaBus tagCpuExec (h.hw 1 0) (h.hw 1 1) (h.hw 1 2) (h.hw 1 3) (h.hw 1 4)
        (h.hw 1 5) (heC 0) (heC 1) (heC 2) (heC 3) (heC 4))
      (d1_c _) (fp11 betaBus tagCpuExec (h.hw 1 11) (h.hw 1 6) (h.hw 1 7) (h.hw 1 8) (h.hw 1 9)
        (h.hw 1 10) (heN 0) (heN 1) (heN 2) (heN 3) (heN 4)))
    (leaf2_11_22 alphaLu
      (d1_c _) (fp6 betaBus tagRom (h.hw 1 1) (h.hw 1 15) (h.hw 1 16) (h.hw 1 17) (h.hw 1 18) (h.hw 1 19))
      (d1_c _) (fp3 betaBus tagXor (h.hw 1 12) (d1_c _) (h.hw 1 12)))
    (leaf2_11_22 alphaLu
      (d1_c _) (fp3 betaBus tagXor (h.hw 1 13) (d1_c _) (h.hw 1 13))
      (d1_c _) (fp3 betaBus tagXor (h.hw 1 14) (d1_c _) (h.hw 1 14)))

theorem cpuAluLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => cpuAluLeaves alphaLu betaBus (w x)) := by
  unfold cpuAluLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (cpuSharedLeaves_hasArrDeg alphaLu betaBus xHi w sIn h
        (eCur := fun x k => w x 0 ⟨k.val, by omega⟩) (eNext := fun x k => w x 0 ⟨5 + k.val, by omega⟩)
        (fun _ => h.hw 0 _) (fun _ => h.hw 0 _))
      (hasArrDeg_replicate_empty 13)

theorem cpuMemExtLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => cpuMemExtLeaves alphaLu betaBus (w x)) := by
  have hcEn : HasDegE 1 (fun x => ((((w x 2 9).add (w x 2 10)).add (w x 2 11)).add ((w x 2 12).add (w x 2 13)))) :=
    hasDegE_add (hasDegE_add (hasDegE_add (h.hw 2 9) (h.hw 2 10)) (h.hw 2 11))
                (hasDegE_add (h.hw 2 12) (h.hw 2 13))
  have haddr : HasDegE 1 (fun x => (w x 1 3).add (w x 1 19)) := hasDegE_add (h.hw 1 3) (h.hw 1 19)
  have hts : HasDegE 1 (fun x => (w x 1 0).add GoldilocksExt5.one) := hasDegE_add (h.hw 1 0) (d1_c _)
  unfold cpuMemExtLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (cpuSharedLeaves_hasArrDeg alphaLu betaBus xHi w sIn h
          (eCur := fun x k => w x 2 ⟨k.val, by omega⟩) (eNext := fun x k => w x 0 ⟨15 + k.val, by omega⟩)
          (fun _ => h.hw 2 _) (fun _ => h.hw 0 _))
        (arr4
          (leaf1_11_22 alphaLu (hasDegE_neg hcEn)
            (fp7 betaBus tagMem haddr (h.hw 2 5) (h.hw 0 5) (h.hw 0 6) (h.hw 0 7) (h.hw 0 8) (h.hw 0 9)))
          (leaf2_11_22 alphaLu
            (hasDegE_sub hcEn (h.hw 2 10))
            (fp7 betaBus tagMem haddr hts (h.hw 0 5) (h.hw 0 6) (h.hw 0 7) (h.hw 0 8) (h.hw 0 9))
            (h.hw 2 10)
            (fp7 betaBus tagMem haddr hts (h.hw 2 0) (h.hw 2 1) (h.hw 2 2) (h.hw 2 3) (h.hw 2 4)))
          (leaf2_11_22 alphaLu
            hcEn (fp3 betaBus tagXor (h.hw 2 6) (d1_c _) (h.hw 2 6))
            hcEn (fp3 betaBus tagXor (h.hw 2 7) (d1_c _) (h.hw 2 7)))
          (leaf1_11_22 alphaLu hcEn (fp3 betaBus tagXor (h.hw 2 8) (d1_c _) (h.hw 2 8)))))
      (hasArrDeg_replicate_empty 9)

theorem cpuIoLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => cpuIoLeaves alphaLu betaBus (w x)) := by
  unfold cpuIoLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (cpuSharedLeaves_hasArrDeg alphaLu betaBus xHi w sIn h
          (eCur := fun x k => w x 0 ⟨k.val, by omega⟩) (eNext := fun x k => w x 0 ⟨k.val, by omega⟩)
          (fun _ => h.hw 0 _) (fun _ => h.hw 0 _))
        (arr8
          (leaf1_11_22 alphaLu (h.hw 2 0)
            (fp5 betaBus tagPubIo (hasDegE_add (h.hw 1 3) (h.hw 1 19)) (h.hw 1 7) (h.hw 1 8) (h.hw 1 9) (h.hw 1 10)))
          (leaf1_11_22 alphaLu (h.hw 2 1)
            (fp6 betaBus tagB2Call (h.hw 1 0) (h.hw 1 2) (h.hw 1 3) (h.hw 1 4) (h.hw 1 17) (h.hw 1 5)))
          (leaf1_11_22 alphaLu (h.hw 2 2)
            (fp5 betaBus tagB2MerkleCall (h.hw 1 0) (h.hw 1 2) (h.hw 1 3) (h.hw 1 4) (h.hw 1 17)))
          (leaf1_11_22 alphaLu (h.hw 2 3)
            (fp7 betaBus tagPackCall (h.hw 1 0) (d1_c _) (h.hw 1 3) (h.hw 1 4) (h.hw 1 2) (d1_c _) (d1_c _)))
          (leaf1_11_22 alphaLu (h.hw 2 4)
            (fp7 betaBus tagPackCall (h.hw 1 0) (d1_c _) (h.hw 1 2) (h.hw 1 3) (h.hw 1 4) (h.hw 1 5) (h.hw 0 0)))
          (leaf1_11_22 alphaLu (h.hw 2 5)
            (fp7 betaBus tagPackCall (h.hw 1 0) (d1_c _) (h.hw 1 2) (h.hw 1 3) (d1_c _) (d1_c _) (d1_c _)))
          (leaf1_11_22 alphaLu (h.hw 2 6)
            (fp6 betaBus tagB2Out (h.hw 1 2) (h.hw 1 17) (h.hw 1 7) (h.hw 1 8) (h.hw 1 9) (h.hw 1 10)))
          (leaf1_11_22 alphaLu (h.hw 2 7)
            (fp7 betaBus tagPackCall (h.hw 1 0) (h.hw 1 17) (h.hw 1 2) (d1_c _) (h.hw 1 7) (h.hw 1 8) (d1_c _)))))
      (hasArrDeg_replicate_empty 5)

theorem sRomLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => sRomLeaves alphaLu betaBus (w x)) := by
  have hw0Lo : HasDegE 1 (fun x =>
      (((w x 0 9).add ((ext5OfNat 256).mul (w x 0 10))).add
       ((ext5OfNat 65536).mul (w x 0 11))).add ((ext5OfNat 16777216).mul (w x 0 12))) :=
    hasDegE_add (hasDegE_add (hasDegE_add (h.hw 0 9) (hasDegE_const_mul _ (h.hw 0 10)))
      (hasDegE_const_mul _ (h.hw 0 11))) (hasDegE_const_mul _ (h.hw 0 12))
  have himmLo : HasDegE 1 (fun x => lo32 (fun j : Fin 8 => w x 1 ⟨j.val, by omega⟩)) :=
    hasDegE_lo32 fun _ => h.hw 1 _
  have himmHi : HasDegE 1 (fun x => hi32 (fun j : Fin 8 => w x 1 ⟨j.val, by omega⟩)) :=
    hasDegE_hi32 fun _ => h.hw 1 _
  have hxb : ∀ idx : Fin 14, HasDegE 1 (fun x =>
      (#[w x 0 1, w x 0 2, w x 0 9, w x 0 10, w x 0 11, w x 0 12,
         w x 1 0, w x 1 1, w x 1 2, w x 1 3, w x 1 4, w x 1 5, w x 1 6, w x 1 7])[idx.val]!) := by
    intro idx; fin_cases idx <;> exact h.hw _ _
  unfold sRomLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (hasArrDeg_ofFn _ fun s =>
          leaf2_11_22 alphaLu
            (d1_c _) (fp3 betaBus tagXor (hxb ⟨2 * s.val, by omega⟩) (d1_c _) (hxb ⟨2 * s.val, by omega⟩))
            (d1_c _) (fp3 betaBus tagXor (hxb ⟨2 * s.val + 1, by omega⟩) (d1_c _) (hxb ⟨2 * s.val + 1, by omega⟩)))
        (arr4
          (leaf2_11_22 alphaLu
            (d1_c _) (fp1 betaBus tagRomChain (h.hw 0 0))
            (d1_c _) (fp1 betaBus tagRomChain (hasDegE_add (h.hw 0 0) (d1_c _))))
          (leaf1_11_22 alphaLu (d1_c _) (fp2 betaBus tagRomBlkAuth (h.hw 0 3) (h.hw 0 4)))
          (leaf1_11_22 alphaLu (d1_c _)
            (fp5 betaBus tagU64Pack (hasDegE_add (hasDegE_const_mul _ (h.hw 0 3)) (h.hw 0 5))
              hw0Lo (h.hw 0 0) himmLo himmHi))
          (leaf1_11_22 alphaLu (hasDegE_neg (h.hw 0 13))
            (fp6 betaBus tagRom (h.hw 0 0) (h.hw 0 9) (h.hw 0 10) (h.hw 0 11) (h.hw 0 12)
              (hasDegE_add himmLo (hasDegE_const_mul _ himmHi))))))
      (hasArrDeg_replicate_empty 5)

theorem sMemLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => sMemLeaves alphaLu betaBus (w x)) := by
  unfold sMemLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (arr5
        (leaf2_11_22 alphaLu
          (d1_c _) (fp1 betaBus tagMemInit (h.hw 0 0))
          (d1_c _) (fp1 betaBus tagMemInit (hasDegE_add (h.hw 0 0) (d1_c _))))
        (leaf2_11_22 alphaLu
          (d1_c _) (fp7 betaBus tagMem (h.hw 0 0) (d1_c _) (d1_c _) (d1_c _) (d1_c _) (d1_c _) (d1_c _))
          (d1_c _) (fp7 betaBus tagMem (h.hw 0 0) (h.hw 0 3) (h.hw 0 7) (h.hw 0 8) (h.hw 0 9) (h.hw 0 10) (h.hw 0 11)))
        (leaf2_11_22 alphaLu
          (d1_c _) (fp3 betaBus tagXor (h.hw 0 1) (d1_c _) (h.hw 0 1))
          (d1_c _) (fp3 betaBus tagXor (h.hw 0 2) (d1_c _) (h.hw 0 2)))
        (leaf2_11_22 alphaLu
          (d1_c _) (fp3 betaBus tagXor (h.hw 0 4) (d1_c _) (h.hw 0 4))
          (d1_c _) (fp3 betaBus tagXor (h.hw 0 5) (d1_c _) (h.hw 0 5)))
        (leaf1_11_22 alphaLu (d1_c _) (fp3 betaBus tagXor (h.hw 0 6) (d1_c _) (h.hw 0 6))))
      (hasArrDeg_replicate_empty 11)

theorem msgScheduleLeaves_hasLeaves16Deg (q : Fin 4) (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => msgScheduleLeaves q alphaLu betaBus (w x)) := by
  unfold msgScheduleLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_ofFn _ fun _ =>
        leaf2_11_22 alphaLu
          (d1_c _) (fp6 betaBus tagMsgPair (hasDegE_add (h.hw 2 0) (d1_c _)) (d1_c _)
            (h.hw 0 _) (h.hw 1 _) (h.hw 0 _) (h.hw 1 _))
          (d1_c _) (fp6 betaBus tagMsgPair (hasDegE_add (h.hw 2 0) (d1_c _)) (d1_c _)
            (h.hw 0 _) (h.hw 1 _) (h.hw 0 _) (h.hw 1 _)))
      (hasArrDeg_ofFn _ fun _ =>
        leaf2_11_22 alphaLu
          (d1_c _) (fp5 betaBus tagU64Pack (hasDegE_add (hasDegE_const_mul _ (h.hw 2 0)) (d1_c _))
            (h.hw 0 _) (h.hw 1 _) (h.hw 0 _) (h.hw 1 _))
          (d1_c _) (fp5 betaBus tagU64Pack (hasDegE_add (hasDegE_const_mul _ (h.hw 2 0)) (d1_c _))
            (h.hw 0 _) (h.hw 1 _) (h.hw 0 _) (h.hw 1 _)))

theorem dMerkleLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => dMerkleLeaves alphaLu betaBus (w x)) := by
  have homV7 : HasDegE 1 (fun x => GoldilocksExt5.one.sub (w x 2 3)) := hasDegE_sub (d1_c _) (h.hw 2 3)
  unfold dMerkleLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (hasArrDeg_append
          (hasArrDeg_append
            (hasArrDeg_append
              (hasArrDeg_append
                (hasArrDeg_ofFn _ fun _ =>
                  leaf2_11_22 alphaLu
                    (d1_c _) (fp6 betaBus tagB2Out (h.hw 2 0) (d1_c _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _))
                    (d1_c _) (fp6 betaBus tagB2Out (h.hw 2 0) (d1_c _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _)))
                (hasArrDeg_ofFn _ fun _ =>
                  leaf2_11_22 alphaLu
                    (d1_c _) (fp6 betaBus tagB2Out (h.hw 2 1) (d1_c _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _))
                    (d1_c _) (fp6 betaBus tagB2Out (h.hw 2 1) (d1_c _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _))))
              (hasArrDeg_ofFn _ fun _ =>
                leaf2_11_22 alphaLu
                  (d1_c _) (fp7 betaBus tagB2In (h.hw 2 2) (d1_c _) (d1_c _)
                    (hasDegE_add (hasDegE_mul_const _ homV7) (hasDegE_mul_const _ (h.hw 2 3)))
                    (hasDegE_add (hasDegE_mul_const _ homV7) (hasDegE_mul_const _ (h.hw 2 3))) (d1_c _) (d1_c _))
                  (d1_c _) (fp7 betaBus tagB2In (h.hw 2 2) (d1_c _) (d1_c _)
                    (hasDegE_add (hasDegE_mul_const _ homV7) (hasDegE_mul_const _ (h.hw 2 3)))
                    (hasDegE_add (hasDegE_mul_const _ homV7) (hasDegE_mul_const _ (h.hw 2 3))) (d1_c _) (d1_c _))))
            (hasArrDeg_ofFn _ fun _ =>
              leaf2_11_22 alphaLu
                (d1_c _) (fp5 betaBus tagU64Pack (hasDegE_add (hasDegE_const_mul _ (h.hw 2 2)) (d1_c _))
                  (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _))
                (d1_c _) (fp5 betaBus tagU64Pack (hasDegE_add (hasDegE_const_mul _ (h.hw 2 2)) (d1_c _))
                  (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _))))
          (hasArrDeg_ofFn _ fun _ =>
            leaf2_11_22 alphaLu
              (d1_c _) (fp5 betaBus tagU64Pack (hasDegE_add (hasDegE_const_mul _ (h.hw 2 2)) (d1_c _))
                (h.hw 1 _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _))
              (d1_c _) (fp5 betaBus tagU64Pack (hasDegE_add (hasDegE_const_mul _ (h.hw 2 2)) (d1_c _))
                (h.hw 1 _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _))))
        (arr1 (leaf1_11_22 alphaLu (d1_c _)
          (fp5 betaBus tagB2MerkleCall (h.hw 2 4) (h.hw 2 2) (h.hw 2 0) (h.hw 2 1) (h.hw 2 3)))))
      (hasArrDeg_replicate_empty 3)

theorem whirVerDMerkleLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => whirVerDMerkleLeaves alphaLu betaBus (w x)) := by
  have huseL : HasDegE 1 (fun x => GoldilocksExt5.one.sub (w x 2 5)) := hasDegE_sub (d1_c _) (h.hw 2 5)
  have huseR : HasDegE 1 (fun x => GoldilocksExt5.one.sub (w x 2 3)) := hasDegE_sub (d1_c _) (h.hw 2 3)
  unfold whirVerDMerkleLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (hasArrDeg_append
          (hasArrDeg_append
            (hasArrDeg_append
              (hasArrDeg_append
                (hasArrDeg_ofFn _ fun _ =>
                  leaf2_11_22 alphaLu
                    huseL (fp6 betaBus tagB2Out (h.hw 2 0) (d1_c _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _))
                    huseL (fp6 betaBus tagB2Out (h.hw 2 0) (d1_c _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _)))
                (hasArrDeg_ofFn _ fun _ =>
                  leaf2_11_22 alphaLu
                    huseR (fp6 betaBus tagB2Out (h.hw 2 1) (d1_c _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _))
                    huseR (fp6 betaBus tagB2Out (h.hw 2 1) (d1_c _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _))))
              (hasArrDeg_ofFn _ fun _ =>
                leaf2_11_22 alphaLu
                  (d1_c _) (fp7 betaBus tagB2In (h.hw 2 2) (d1_c _) (d1_c _) (d1_c _) (d1_c _) (d1_c _) (d1_c _))
                  (d1_c _) (fp7 betaBus tagB2In (h.hw 2 2) (d1_c _) (d1_c _) (d1_c _) (d1_c _) (d1_c _) (d1_c _))))
            (hasArrDeg_ofFn _ fun _ =>
              leaf2_11_22 alphaLu
                (hasDegE_const_mul _ huseL) (fp5 betaBus tagU64Pack (hasDegE_add (hasDegE_const_mul _ (h.hw 2 2)) (d1_c _))
                  (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _))
                (hasDegE_const_mul _ huseL) (fp5 betaBus tagU64Pack (hasDegE_add (hasDegE_const_mul _ (h.hw 2 2)) (d1_c _))
                  (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _))))
          (hasArrDeg_ofFn _ fun _ =>
            leaf2_11_22 alphaLu
              (hasDegE_const_mul _ huseR) (fp5 betaBus tagU64Pack (hasDegE_add (hasDegE_const_mul _ (h.hw 2 2)) (d1_c _))
                (h.hw 1 _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _))
              (hasDegE_const_mul _ huseR) (fp5 betaBus tagU64Pack (hasDegE_add (hasDegE_const_mul _ (h.hw 2 2)) (d1_c _))
                (h.hw 1 _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _))))
        (arr1 (leaf1_11_22 alphaLu (d1_c _)
          (fp5 betaBus tagB2MerkleCall (h.hw 2 4) (h.hw 2 2) (h.hw 2 0) (h.hw 2 1)
            (hasDegE_add (h.hw 2 3) (hasDegE_const_mul _ (h.hw 2 5)))))))
      (hasArrDeg_replicate_empty 3)

theorem dPackLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => dPackLeaves alphaLu betaBus (w x)) := by
  unfold dPackLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (hasArrDeg_ofFn _ fun _ =>
          leaf2_11_22 alphaLu
            (d1_c _) (fp3 betaBus tagXor (h.hw 0 _) (d1_c _) (h.hw 0 _))
            (d1_c _) (fp3 betaBus tagXor (h.hw 0 _) (d1_c _) (h.hw 0 _)))
        (hasArrDeg_replicate_empty 4))
      (arr4
        (leaf1_11_22 alphaLu (hasDegE_const_mul _ (hasDegE_add (h.hw 2 0) (h.hw 2 4)))
          (fp5 betaBus tagU64Pack (h.hw 2 5) (hasDegE_lo32 fun _ => h.hw 0 _) (hasDegE_hi32 fun _ => h.hw 0 _)
            (hasDegE_lo32 fun _ => h.hw 0 _) (hasDegE_hi32 fun _ => h.hw 0 _)))
        (leaf1_11_22 alphaLu (h.hw 2 3)
          (fp3 betaBus tagXor (h.hw 1 5) (d1_c _) (hasDegE_add (h.hw 1 5) (d1_c _))))
        hasLeafDeg_empty
        (leaf1_11_22 alphaLu (d1_c _)
          (fp7 betaBus tagPackCall (h.hw 1 7) (h.hw 1 6) (h.hw 1 8) (h.hw 1 9) (h.hw 2 6) (h.hw 2 7) (h.hw 1 10))))

theorem dChainLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => dChainLeaves alphaLu betaBus (w x)) := by
  unfold dChainLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (hasArrDeg_append
          (hasArrDeg_append
            (hasArrDeg_append
              (hasArrDeg_ofFn _ fun _ =>
                leaf2_11_22 alphaLu
                  (hasDegE_neg (h.hw 2 7)) (fp7 betaBus tagB2In (h.hw 2 2) (d1_c _) (d1_c _) (h.hw 0 _) (h.hw 0 _) (h.hw 2 0) (h.hw 2 1))
                  (hasDegE_neg (h.hw 2 7)) (fp7 betaBus tagB2In (h.hw 2 2) (d1_c _) (d1_c _) (h.hw 0 _) (h.hw 0 _) (h.hw 2 0) (h.hw 2 1)))
              (hasArrDeg_ofFn _ fun _ =>
                leaf2_11_22 alphaLu
                  (hasDegE_sub (h.hw 2 7) (h.hw 2 4)) (fp6 betaBus tagB2Out (h.hw 2 3) (d1_c _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _))
                  (hasDegE_sub (h.hw 2 7) (h.hw 2 4)) (fp6 betaBus tagB2Out (h.hw 2 3) (d1_c _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _))))
            (arr2
              (leaf1_11_22 alphaLu (h.hw 2 4)
                (fp6 betaBus tagV7Circ (d1_c _) (h.hw 2 8) (h.hw 0 12) (h.hw 0 13) (h.hw 0 14) (h.hw 0 15)))
              (leaf2_11_22 alphaLu
                (hasDegE_neg (h.hw 2 6)) (fp3 betaBus tagRomHashChain (h.hw 2 2) (h.hw 2 12) (h.hw 2 1))
                (hasDegE_sub (h.hw 2 6) (h.hw 2 14))
                (fp3 betaBus tagRomHashChain (h.hw 2 3) (hasDegE_sub (h.hw 2 12) (d1_c _)) (d1_c _)))))
          (hasArrDeg_ofFn _ fun _ =>
            leaf2_11_22 alphaLu
              (h.hw 2 5) (fp6 betaBus tagB2Out (h.hw 2 9) (d1_c _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _))
              (h.hw 2 5) (fp6 betaBus tagB2Out (h.hw 2 9) (d1_c _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _))))
        (hasArrDeg_ofFn _ fun _ =>
          leaf1_11_22 alphaLu (hasDegE_const_mul _ (h.hw 2 5))
            (fp5 betaBus tagU64Pack (hasDegE_add (h.hw 2 10) (d1_c _)) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _) (h.hw 1 _))))
      (arr2
        (leaf2_11_22 alphaLu
          (hasDegE_neg (hasDegE_sub (h.hw 2 7) (h.hw 2 6)))
          (fp6 betaBus tagB2Call (h.hw 2 11) (h.hw 2 2) (h.hw 2 0) (h.hw 2 1) (h.hw 2 4) (h.hw 2 15))
          (hasDegE_neg (h.hw 2 5))
          (fp7 betaBus tagPackCall (h.hw 2 11) (d1_c _) (h.hw 2 10) (h.hw 2 9) (d1_c _) (d1_c _) (d1_c _)))
        (leaf1_11_22 alphaLu (hasDegE_const_mul _ (h.hw 2 6))
          (fp2 betaBus tagRomBlkAuth (h.hw 2 2) (h.hw 2 12))))

theorem dPubLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => dPubLeaves alphaLu betaBus (w x)) := by
  unfold dPubLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (hasArrDeg_append
          (hasArrDeg_ofFn _ fun _ =>
            leaf2_11_22 alphaLu
              (d1_c _) (fp5 betaBus tagPubIo (d1_c _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _))
              (d1_c _) (fp5 betaBus tagPubIo (d1_c _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _)))
          (hasArrDeg_ofFn _ fun _ =>
            leaf2_11_22 alphaLu
              (d1_c _) (fp6 betaBus tagB2Out (h.hw 2 1) (d1_c _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _))
              (d1_c _) (fp6 betaBus tagB2Out (h.hw 2 1) (d1_c _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _) (h.hw 0 _))))
        (arr1 (leaf2_11_22 alphaLu
          (d1_c _) (fp5 betaBus tagPubIo (d1_c _) (h.hw 2 2) (d1_c _) (d1_c _) (d1_c _))
          (d1_c _) (fp3 betaBus tagRomHashChain (h.hw 2 1) (h.hw 2 2) (d1_c _)))))
      (hasArrDeg_replicate_empty 11)

theorem sDagAuthLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => sDagAuthLeaves alphaLu betaBus (w x)) := by
  have hnotC : HasDegE 1 (fun x => GoldilocksExt5.one.sub (w x 0 9)) := hasDegE_sub (d1_c _) (h.hw 0 9)
  have hu16 : ∀ (i : ℕ) (hi : i + 1 < 16),
      HasDegE 1 (fun x => (w x 1 ⟨i, by omega⟩).add ((ext5OfNat 256).mul (w x 1 ⟨i + 1, by omega⟩))) :=
    fun _ _ => hasDegE_add (h.hw 1 _) (hasDegE_const_mul _ (h.hw 1 _))
  have hw0Lo : HasDegE 1 (fun x => lo32 (fun k : Fin 8 => w x 1 ⟨k.val, by omega⟩)) :=
    hasDegE_lo32 fun _ => h.hw 1 _
  have hw0Hi : HasDegE 1 (fun x => hi32 (fun k : Fin 8 => w x 1 ⟨k.val, by omega⟩)) :=
    hasDegE_hi32 fun _ => h.hw 1 _
  have hw1Lo : HasDegE 1 (fun x => lo32 (fun k : Fin 8 => w x 1 ⟨8 + k.val, by omega⟩)) :=
    hasDegE_lo32 fun _ => h.hw 1 _
  have hw1Hi : HasDegE 1 (fun x => hi32 (fun k : Fin 8 => w x 1 ⟨8 + k.val, by omega⟩)) :=
    hasDegE_hi32 fun _ => h.hw 1 _
  unfold sDagAuthLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_ofFn _ fun _ =>
        leaf2_11_22 alphaLu
          (d1_c _) (fp3 betaBus tagXor (h.hw 1 _) (d1_c _) (h.hw 1 _))
          (d1_c _) (fp3 betaBus tagXor (h.hw 1 _) (d1_c _) (h.hw 1 _)))
      (arr8
        (leaf2_11_22 alphaLu
          (d1_c _) (fp3 betaBus tagXor (h.hw 0 1) (d1_c _) (h.hw 0 1))
          (d1_c _) (fp3 betaBus tagXor (h.hw 0 2) (d1_c _) (h.hw 0 2)))
        (leaf2_11_22 alphaLu
          (d1_c _) (fp1 betaBus tagRomChain (h.hw 0 0))
          (d1_c _) (fp1 betaBus tagRomChain (hasDegE_add (h.hw 0 0) (d1_c _))))
        (leaf2_11_22 alphaLu
          (d1_c _) (fp2 betaBus tagRomBlkAuth (h.hw 0 3) (h.hw 0 4))
          (d1_c _) (fp5 betaBus tagU64Pack (hasDegE_add (hasDegE_const_mul _ (h.hw 0 3)) (h.hw 0 5))
            hw0Lo hw0Hi hw1Lo hw1Hi))
        (leaf1_11_22 alphaLu (hasDegE_neg hnotC)
          (fp4 betaBus tagDagOp (hu16 0 (by decide)) (hu16 2 (by decide)) (hu16 4 (by decide)) (hu16 6 (by decide))))
        (leaf1_11_22 alphaLu (hasDegE_neg hnotC)
          (fp4 betaBus tagDagOp (hu16 8 (by decide)) (hu16 10 (by decide)) (hu16 12 (by decide)) (hu16 14 (by decide))))
        (leaf1_11_22 alphaLu hnotC
          (fp3 betaBus tagXor (h.hw 1 15) (d1_c _) (hasDegE_add (h.hw 1 15) (d1_c _))))
        (leaf1_11_22 alphaLu (hasDegE_neg (h.hw 0 10))
          (fp6 betaBus tagExt5Bus (hu16 8 (by decide))
            (hasDegE_add hw0Lo (hasDegE_const_mul _ hw0Hi)) (d1_c _) (d1_c _) (d1_c _) (d1_c _)))
        hasLeafDeg_empty)

private theorem fsmHeaderLeaves_hasArrDeg (h : OuterInputsDeg1 xHi w sIn mHi)
    {eNext yNext : (Fin n → Fp5Model) → Fin 5 → GoldilocksExt5}
    (heN : ∀ k, HasDegE 2 (fun x => eNext x k)) (hyN : ∀ k, HasDegE 2 (fun x => yNext x k)) :
    HasArrDeg 2 2 (fun x => fsmHeaderLeaves alphaLu betaBus (w x) (eNext x) (yNext x)) 4 := by
  unfold fsmHeaderLeaves
  exact arr4
    (leaf1_11_22 alphaLu (d1_c _)
      (fp16 betaBus tagFsmExec (h.hw 1 0) (h.hw 1 1) (h.hw 1 3) (h.hw 1 4) (h.hw 1 5) (h.hw 1 6)
        (h.hw 2 0) (h.hw 2 1) (h.hw 2 2) (h.hw 2 3) (h.hw 2 4)
        (h.hw 2 5) (h.hw 2 6) (h.hw 2 7) (h.hw 2 8) (h.hw 2 9)))
    (leaf1_22 alphaLu (d2_c _)
      (fp16 betaBus tagFsmExec (d2_of_1 (h.hw 1 7)) (d2_of_1 (h.hw 1 8)) (d2_of_1 (h.hw 1 10))
        (d2_of_1 (h.hw 1 11)) (d2_of_1 (h.hw 1 12)) (d2_of_1 (h.hw 1 13))
        (heN 0) (heN 1) (heN 2) (heN 3) (heN 4) (hyN 0) (hyN 1) (hyN 2) (hyN 3) (hyN 4)))
    (leaf2_11_22 alphaLu
      (d1_c _) (fp6 betaBus tagPhaseCfg (h.hw 1 1) (h.hw 1 17) (h.hw 1 18) (h.hw 1 19) (h.hw 3 0) (h.hw 3 1))
      (d1_c _) (fp3 betaBus tagXor (h.hw 1 14) (d1_c _) (h.hw 1 14)))
    (leaf2_11_22 alphaLu
      (d1_c _) (fp3 betaBus tagXor (h.hw 1 15) (d1_c _) (h.hw 1 15))
      (d1_c _) (fp3 betaBus tagXor (h.hw 1 16) (d1_c _) (h.hw 1 16)))

theorem fsmMathALeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => fsmMathALeaves alphaLu betaBus (w x)) := by
  have hkeepE : HasDegE 1 (fun x => (((w x 2 15).add (w x 2 17)).add (w x 2 19)).add (w x 1 2)) :=
    hasDegE_add (hasDegE_add (hasDegE_add (h.hw 2 15) (h.hw 2 17)) (h.hw 2 19)) (h.hw 1 2)
  have hwrMem : HasDegE 1 (fun x => (w x 2 16).add (w x 2 19)) := hasDegE_add (h.hw 2 16) (h.hw 2 19)
  have hmemEn : HasDegE 1 (fun x => GoldilocksExt5.one.sub (w x 1 2)) := hasDegE_sub (d1_c _) (h.hw 1 2)
  have hen : ∀ k : Fin 5, HasDegE 2 (fun x =>
      ((GoldilocksExt5.one.sub ((((w x 2 15).add (w x 2 17)).add (w x 2 19)).add (w x 1 2))).mul (w x 0 ⟨15 + k.val, by omega⟩)).add
      (((((w x 2 15).add (w x 2 17)).add (w x 2 19)).add (w x 1 2)).mul (w x 2 ⟨k.val, by omega⟩))) :=
    fun _ => hasDegE_add (hasDegE_mul (hasDegE_sub (d1_c _) hkeepE) (h.hw 0 _)) (hasDegE_mul hkeepE (h.hw 2 _))
  have hyn : ∀ k : Fin 5, HasDegE 2 (fun x =>
      ((w x 2 15).mul (w x 0 ⟨15 + k.val, by omega⟩)).add
      ((GoldilocksExt5.one.sub (w x 2 15)).mul (w x 2 ⟨5 + k.val, by omega⟩))) :=
    fun _ => hasDegE_add (hasDegE_mul (h.hw 2 15) (h.hw 0 _))
                         (hasDegE_mul (hasDegE_sub (d1_c _) (h.hw 2 15)) (h.hw 2 _))
  have haddr : HasDegE 2 (fun x => (w x 1 18).add ((w x 1 19).mul (w x 1 5))) :=
    hasDegE_add (d2_of_1 (h.hw 1 18)) (hasDegE_mul (h.hw 1 19) (h.hw 1 5))
  have hmnew : ∀ k : Fin 5, HasDegE 2 (fun x =>
      (((w x 2 16).add (w x 2 19)).mul (w x 0 ⟨15 + k.val, by omega⟩)).add
      ((GoldilocksExt5.one.sub ((w x 2 16).add (w x 2 19))).mul (w x 0 ⟨5 + k.val, by omega⟩))) :=
    fun _ => hasDegE_add (hasDegE_mul hwrMem (h.hw 0 _)) (hasDegE_mul (hasDegE_sub (d1_c _) hwrMem) (h.hw 0 _))
  unfold fsmMathALeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (fsmHeaderLeaves_hasArrDeg alphaLu betaBus xHi w sIn h hen hyn)
        (arr4
          (leaf1_22 alphaLu (d2_of_1 (hasDegE_neg hmemEn))
            (fp7 betaBus tagMem haddr (d2_of_1 (h.hw 2 10)) (d2_of_1 (h.hw 0 5)) (d2_of_1 (h.hw 0 6))
              (d2_of_1 (h.hw 0 7)) (d2_of_1 (h.hw 0 8)) (d2_of_1 (h.hw 0 9))))
          (leaf1_22 alphaLu (d2_of_1 hmemEn)
            (fp7 betaBus tagMem haddr (d2_of_1 (hasDegE_add (h.hw 1 0) (d1_c _)))
              (hmnew 0) (hmnew 1) (hmnew 2) (hmnew 3) (hmnew 4)))
          (leaf2_11_22 alphaLu
            hmemEn (fp3 betaBus tagXor (h.hw 2 11) (d1_c _) (h.hw 2 11))
            hmemEn (fp3 betaBus tagXor (h.hw 2 12) (d1_c _) (h.hw 2 12)))
          (leaf1_11_22 alphaLu hmemEn (fp3 betaBus tagXor (h.hw 2 13) (d1_c _) (h.hw 2 13)))))
      (hasArrDeg_replicate_empty 8)

theorem fsmMathBLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => fsmMathBLeaves alphaLu betaBus (w x)) := by
  have hisH : HasDegE 1 (fun x => (w x 2 14).add (w x 2 15)) := hasDegE_add (h.hw 2 14) (h.hw 2 15)
  have hkeepE : HasDegE 1 (fun x => (w x 2 18).add ((w x 1 2).add (w x 1 9))) :=
    hasDegE_add (h.hw 2 18) (hasDegE_add (h.hw 1 2) (h.hw 1 9))
  have hmemEn : HasDegE 1 (fun x => (((w x 2 14).add (w x 2 15)).add (w x 2 16)).add (w x 2 17)) :=
    hasDegE_add (hasDegE_add hisH (h.hw 2 16)) (h.hw 2 17)
  have hen : ∀ k : Fin 5, HasDegE 2 (fun x =>
      ((GoldilocksExt5.one.sub ((w x 2 18).add ((w x 1 2).add (w x 1 9)))).mul (w x 0 ⟨15 + k.val, by omega⟩)).add
      (((w x 2 18).add ((w x 1 2).add (w x 1 9))).mul (w x 2 ⟨k.val, by omega⟩))) :=
    fun _ => hasDegE_add (hasDegE_mul (hasDegE_sub (d1_c _) hkeepE) (h.hw 0 _)) (hasDegE_mul hkeepE (h.hw 2 _))
  have hyn : ∀ k : Fin 5, HasDegE 2 (fun x =>
      ((w x 2 18).mul (w x 0 ⟨15 + k.val, by omega⟩)).add
      ((GoldilocksExt5.one.sub (w x 2 18)).mul (w x 2 ⟨5 + k.val, by omega⟩))) :=
    fun _ => hasDegE_add (hasDegE_mul (h.hw 2 18) (h.hw 0 _))
                         (hasDegE_mul (hasDegE_sub (d1_c _) (h.hw 2 18)) (h.hw 2 _))
  have haddr : HasDegE 2 (fun x =>
      ((w x 1 18).add ((((w x 2 14).add (w x 2 15)).add (w x 2 17)).mul (w x 1 4))).add
      ((w x 2 16).mul (w x 1 5))) :=
    hasDegE_add (hasDegE_add (d2_of_1 (h.hw 1 18)) (hasDegE_mul (hasDegE_add hisH (h.hw 2 17)) (h.hw 1 4)))
                (hasDegE_mul (h.hw 2 16) (h.hw 1 5))
  have hmold : ∀ k : Fin 5, HasDegE 2 (fun x =>
      ((((w x 2 14).add (w x 2 15)).mul (w x 0 ⟨10 + k.val, by omega⟩)).add
       ((w x 2 16).mul ((w x 0 ⟨k.val, by omega⟩).add (w x 2 ⟨k.val, by omega⟩)))).add
      ((w x 2 17).mul (w x 0 ⟨k.val, by omega⟩))) :=
    fun _ => hasDegE_add
      (hasDegE_add (hasDegE_mul hisH (h.hw 0 _)) (hasDegE_mul (h.hw 2 16) (hasDegE_add (h.hw 0 _) (h.hw 2 _))))
      (hasDegE_mul (h.hw 2 17) (h.hw 0 _))
  unfold fsmMathBLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (fsmHeaderLeaves_hasArrDeg alphaLu betaBus xHi w sIn h hen hyn)
        (arr4
          (leaf1_22 alphaLu (d2_of_1 (hasDegE_neg hmemEn))
            (fp7 betaBus tagMem haddr (d2_of_1 (h.hw 2 10)) (hmold 0) (hmold 1) (hmold 2) (hmold 3) (hmold 4)))
          (leaf1_22 alphaLu (d2_of_1 hmemEn)
            (fp7 betaBus tagMem haddr (d2_of_1 (hasDegE_add (h.hw 1 0) (d1_c _)))
              (hmold 0) (hmold 1) (hmold 2) (hmold 3) (hmold 4)))
          (leaf2_11_22 alphaLu
            hmemEn (fp3 betaBus tagXor (h.hw 2 11) (d1_c _) (h.hw 2 11))
            hmemEn (fp3 betaBus tagXor (h.hw 2 12) (d1_c _) (h.hw 2 12)))
          (leaf1_11_22 alphaLu hmemEn (fp3 betaBus tagXor (h.hw 2 13) (d1_c _) (h.hw 2 13)))))
      (hasArrDeg_replicate_empty 8)

theorem fsmMerkleLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => fsmMerkleLeaves alphaLu betaBus (w x)) := by
  have hisR0 : HasDegE 1 (fun x => (w x 2 14).add (w x 2 15)) := hasDegE_add (h.hw 2 14) (h.hw 2 15)
  have hmemEn : HasDegE 1 (fun x => (((w x 2 14).add (w x 2 15)).add (w x 2 17)).add (w x 2 18)) :=
    hasDegE_add (hasDegE_add hisR0 (h.hw 2 17)) (h.hw 2 18)
  have hkeepE : HasDegE 1 (fun x => (((w x 2 14).add (w x 2 15)).add (w x 2 16)).add (w x 1 9)) :=
    hasDegE_add (hasDegE_add hisR0 (h.hw 2 16)) (h.hw 1 9)
  have hen : ∀ k : Fin 5, HasDegE 2 (fun x =>
      let addOne := if k.val == 0 then w x 2 15 else GoldilocksExt5.zero
      ((((((w x 2 14).add (w x 2 15)).add (w x 2 16)).add (w x 1 9)).mul (w x 2 ⟨k.val, by omega⟩)).add addOne |>.add
        ((w x 2 17).mul (w x 0 ⟨15 + k.val, by omega⟩))).add
        ((w x 2 18).mul (w x 0 ⟨k.val, by omega⟩))) := fun k => by
    have hadd1 : HasDegE 2 (fun x => if k.val == 0 then w x 2 15 else GoldilocksExt5.zero) := by
      split_ifs; exact d2_of_1 (h.hw 2 15); exact d2_c _
    exact hasDegE_add (hasDegE_add (hasDegE_add (hasDegE_mul hkeepE (h.hw 2 _)) hadd1)
      (hasDegE_mul (h.hw 2 17) (h.hw 0 _))) (hasDegE_mul (h.hw 2 18) (h.hw 0 _))
  have hyn : ∀ k : Fin 5, HasDegE 2 (fun x =>
      (GoldilocksExt5.one.sub (w x 1 2)).mul (w x 2 ⟨5 + k.val, by omega⟩)) :=
    fun _ => hasDegE_mul (hasDegE_sub (d1_c _) (h.hw 1 2)) (h.hw 2 _)
  have haddr : HasDegE 2 (fun x => (w x 1 18).add ((w x 1 19).mul (w x 1 5))) :=
    hasDegE_add (d2_of_1 (h.hw 1 18)) (hasDegE_mul (h.hw 1 19) (h.hw 1 5))
  have hmold : ∀ k : Fin 5, HasDegE 2 (fun x =>
      (((w x 2 14).add (w x 2 15)).mul (w x 0 ⟨10 + k.val, by omega⟩)).add
      (((w x 2 17).add (w x 2 18)).mul (w x 0 ⟨5 + k.val, by omega⟩))) :=
    fun _ => hasDegE_add (hasDegE_mul hisR0 (h.hw 0 _))
                         (hasDegE_mul (hasDegE_add (h.hw 2 17) (h.hw 2 18)) (h.hw 0 _))
  have hmnew : ∀ k : Fin 5, HasDegE 2 (fun x =>
      (((w x 2 14).add (w x 2 15)).mul (w x 0 ⟨15 + k.val, by omega⟩)).add
      (((w x 2 17).add (w x 2 18)).mul (w x 0 ⟨5 + k.val, by omega⟩))) :=
    fun _ => hasDegE_add (hasDegE_mul hisR0 (h.hw 0 _))
                         (hasDegE_mul (hasDegE_add (h.hw 2 17) (h.hw 2 18)) (h.hw 0 _))
  unfold fsmMerkleLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (hasArrDeg_append
        (fsmHeaderLeaves_hasArrDeg alphaLu betaBus xHi w sIn h hen hyn)
        (arr5
          (leaf1_22 alphaLu (d2_of_1 (hasDegE_neg hmemEn))
            (fp7 betaBus tagMem haddr (d2_of_1 (h.hw 2 10)) (hmold 0) (hmold 1) (hmold 2) (hmold 3) (hmold 4)))
          (leaf1_22 alphaLu (d2_of_1 hmemEn)
            (fp7 betaBus tagMem haddr (d2_of_1 (hasDegE_add (h.hw 1 0) (d1_c _)))
              (hmnew 0) (hmnew 1) (hmnew 2) (hmnew 3) (hmnew 4)))
          (leaf2_11_22 alphaLu
            hmemEn (fp3 betaBus tagXor (h.hw 2 11) (d1_c _) (h.hw 2 11))
            hmemEn (fp3 betaBus tagXor (h.hw 2 12) (d1_c _) (h.hw 2 12)))
          (leaf1_11_22 alphaLu hmemEn (fp3 betaBus tagXor (h.hw 2 13) (d1_c _) (h.hw 2 13)))
          (leaf1_11_22 alphaLu (h.hw 2 15)
            (fp7 betaBus tagPackCall (hasDegE_const_mul _ (h.hw 1 0)) (d1_c _)
              (h.hw 1 6) (h.hw 2 19) (h.hw 2 0) (d1_c _) (d1_c _)))))
      (hasArrDeg_replicate_empty 7)

theorem fsmChLeaves_hasLeaves16Deg (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasLeaves16Deg 2 2 (fun x => fsmChLeaves alphaLu betaBus (w x)) := by
  have hoh : ∀ k : Fin 20, HasDegE 1 (fun x => fsmChOh (w x) k) := fun k => by
    unfold fsmChOh; split_ifs <;> exact h.hw _ _
  have heB04 : HasDegE 1 (fun x => (fsmChOh (w x) ⟨0, by decide⟩).add (fsmChOh (w x) ⟨3, by decide⟩)) :=
    hasDegE_add (hoh _) (hoh _)
  have heMrg : HasDegE 1 (fun x => (fsmChOh (w x) ⟨7, by decide⟩).add (fsmChOh (w x) ⟨9, by decide⟩)) :=
    hasDegE_add (hoh _) (hoh _)
  have heKeep : HasDegE 1 (fun x =>
      (((((GoldilocksExt5.one.sub ((fsmChOh (w x) ⟨0, by decide⟩).add (fsmChOh (w x) ⟨3, by decide⟩))).sub
        ((fsmChOh (w x) ⟨7, by decide⟩).add (fsmChOh (w x) ⟨9, by decide⟩))).sub
        (fsmChOh (w x) ⟨10, by decide⟩)).sub (fsmChOh (w x) ⟨12, by decide⟩)).sub
        (fsmChOh (w x) ⟨13, by decide⟩)).sub (fsmChOh (w x) ⟨18, by decide⟩)) :=
    hasDegE_sub (hasDegE_sub (hasDegE_sub (hasDegE_sub (hasDegE_sub
      (hasDegE_sub (d1_c _) heB04) heMrg) (hoh _)) (hoh _)) (hoh _)) (hoh _)
  have hen : ∀ k : Fin 5, HasDegE 2 (fun x =>
      let oh := fsmChOh (w x)
      let eB04 := (oh ⟨0, by decide⟩).add (oh ⟨3, by decide⟩)
      let eMrg := (oh ⟨7, by decide⟩).add (oh ⟨9, by decide⟩)
      let eMrk := oh ⟨10, by decide⟩
      let ePop := oh ⟨12, by decide⟩
      let eRot := oh ⟨13, by decide⟩
      let eSet0 := oh ⟨18, by decide⟩
      let eKeep := (((((GoldilocksExt5.one.sub eB04).sub eMrg).sub eMrk).sub ePop).sub eRot).sub eSet0
      match k.val with
      | 0 => (((((eKeep.mul (w x 2 0)).add ((eB04.add ePop).mul (w x 0 0))).add eMrg).add
               (eMrk.mul (w x 0 1))).add (eRot.mul (w x 2 1))).add (eSet0.mul (w x 1 5))
      | 1 => (((((eKeep.mul (w x 2 1)).add ((eB04.add ePop).mul (w x 0 1))).add
               (eMrg.mul (w x 2 5))).add (eMrk.mul ((w x 0 2).add GoldilocksExt5.one))).add (eRot.mul (w x 2 2)))
      | 2 => (((((eKeep.mul (w x 2 2)).add ((eB04.add ePop).mul (w x 0 2))).add
               ((oh ⟨7, by decide⟩).mul (w x 2 2))).add ((oh ⟨9, by decide⟩).mul (w x 2 1))).add
               (eMrk.mul (w x 0 3))).add (eRot.mul (w x 2 3))
      | 3 => (((((eKeep.mul (w x 2 3)).add ((eB04.add ePop).mul (w x 0 3))).add
               ((oh ⟨7, by decide⟩).mul (w x 2 3))).add
               (((oh ⟨9, by decide⟩).mul ((w x 2 2).sub (w x 1 19))).mul inv2Ext5)).add
               (eMrk.mul (w x 0 4))).add (eRot.mul (w x 2 4))
      | _ => ((eKeep.mul (w x 2 4)).add (ePop.mul (w x 0 4))).add (eRot.mul (w x 1 5))) := by
    intro k
    fin_cases k
    · exact hasDegE_add (hasDegE_add (hasDegE_add (hasDegE_add (hasDegE_add
        (hasDegE_mul heKeep (h.hw 2 0)) (hasDegE_mul (hasDegE_add heB04 (hoh _)) (h.hw 0 0)))
        (d2_of_1 heMrg)) (hasDegE_mul (hoh _) (h.hw 0 1))) (hasDegE_mul (hoh _) (h.hw 2 1)))
        (hasDegE_mul (hoh _) (h.hw 1 5))
    · exact hasDegE_add (hasDegE_add (hasDegE_add (hasDegE_add
        (hasDegE_mul heKeep (h.hw 2 1)) (hasDegE_mul (hasDegE_add heB04 (hoh _)) (h.hw 0 1)))
        (hasDegE_mul heMrg (h.hw 2 5))) (hasDegE_mul (hoh _) (hasDegE_add (h.hw 0 2) (d1_c _))))
        (hasDegE_mul (hoh _) (h.hw 2 2))
    · exact hasDegE_add (hasDegE_add (hasDegE_add (hasDegE_add (hasDegE_add
        (hasDegE_mul heKeep (h.hw 2 2)) (hasDegE_mul (hasDegE_add heB04 (hoh _)) (h.hw 0 2)))
        (hasDegE_mul (hoh _) (h.hw 2 2))) (hasDegE_mul (hoh _) (h.hw 2 1)))
        (hasDegE_mul (hoh _) (h.hw 0 3))) (hasDegE_mul (hoh _) (h.hw 2 3))
    · exact hasDegE_add (hasDegE_add (hasDegE_add (hasDegE_add (hasDegE_add
        (hasDegE_mul heKeep (h.hw 2 3)) (hasDegE_mul (hasDegE_add heB04 (hoh _)) (h.hw 0 3)))
        (hasDegE_mul (hoh _) (h.hw 2 3))) (hasDegE_mul_const _ (hasDegE_mul (hoh _) (hasDegE_sub (h.hw 2 2) (h.hw 1 19)))))
        (hasDegE_mul (hoh _) (h.hw 0 4))) (hasDegE_mul (hoh _) (h.hw 2 4))
    · exact hasDegE_add (hasDegE_add (hasDegE_mul heKeep (h.hw 2 4)) (hasDegE_mul (hoh _) (h.hw 0 4)))
        (hasDegE_mul (hoh _) (h.hw 1 5))
  have hyn : ∀ k : Fin 5, HasDegE 2 (fun x =>
      if k.val == 0 then (w x 2 5).add ((ext5OfNat 26).mul ((fsmChOh (w x) ⟨7, by decide⟩).add (fsmChOh (w x) ⟨9, by decide⟩)))
      else w x 2 ⟨5 + k.val, by omega⟩) := fun k => by
    split_ifs
    · exact d2_of_1 (hasDegE_add (h.hw 2 5) (hasDegE_const_mul _ heMrg))
    · exact d2_of_1 (h.hw 2 _)
  have hchMem : HasDegE 1 (fun x => (fsmChOh (w x) ⟨2, by decide⟩).add (fsmChOh (w x) ⟨10, by decide⟩)) :=
    hasDegE_add (hoh _) (hoh _)
  have haddr : HasDegE 1 (fun x => ((w x 1 18).add (w x 0 5)).add ((ext5OfNat 256).mul (w x 0 6))) :=
    hasDegE_add (hasDegE_add (h.hw 1 18) (h.hw 0 5)) (hasDegE_const_mul _ (h.hw 0 6))
  have hfour : HasDegE 1 (fun x => (ext5OfNat 4).mul (w x 1 0)) := hasDegE_const_mul _ (h.hw 1 0)
  have hp0j : HasDegE 1 (fun x => (w x 1 18).add (w x 1 4)) := hasDegE_add (h.hw 1 18) (h.hw 1 4)
  have hisSib : HasDegE 1 (fun x => (fsmChOh (w x) ⟨8, by decide⟩).add (fsmChOh (w x) ⟨9, by decide⟩)) :=
    hasDegE_add (hoh _) (hoh _)
  have hpbSib : HasDegE 1 (fun x => (((ext5OfNat 8).mul (w x 2 5)).add (w x 1 18)).add
      ((ext5OfNat 2).mul (fsmChOh (w x) ⟨9, by decide⟩))) :=
    hasDegE_add (hasDegE_add (hasDegE_const_mul _ (h.hw 2 5)) (h.hw 1 18)) (hasDegE_const_mul _ (hoh _))
  unfold fsmChLeaves
  exact hasArrDeg_toLeaves16 <| hasArrDeg_congr_len (by decide) <|
    hasArrDeg_append
      (fsmHeaderLeaves_hasArrDeg alphaLu betaBus xHi w sIn h hen hyn)
      (arr12
        (leaf1_11_22 alphaLu (hasDegE_neg hchMem)
          (fp7 betaBus tagMem haddr (h.hw 2 10) (h.hw 0 0) (h.hw 0 1) (h.hw 0 2) (h.hw 0 3) (h.hw 0 4)))
        (leaf1_22 alphaLu (d2_of_1 hchMem)
          (fp7 betaBus tagMem (d2_of_1 haddr) (d2_of_1 (hasDegE_add (h.hw 1 0) (d1_c _)))
            (hasDegE_mul (hoh _) (hasDegE_add (h.hw 1 5) (h.hw 3 0)))
            (hasDegE_mul (hoh _) (h.hw 0 1)) (hasDegE_mul (hoh _) (h.hw 0 2))
            (hasDegE_mul (hoh _) (h.hw 0 3)) (hasDegE_mul (hoh _) (h.hw 0 4))))
        (leaf2_11_22 alphaLu
          hchMem (fp3 betaBus tagXor (h.hw 2 11) (d1_c _) (h.hw 2 11))
          hchMem (fp3 betaBus tagXor (h.hw 2 12) (d1_c _) (h.hw 2 12)))
        (leaf2_11_22 alphaLu
          hchMem (fp3 betaBus tagXor (h.hw 2 13) (d1_c _) (h.hw 2 13))
          (hoh _) (fp3 betaBus tagXor (h.hw 0 5) (d1_c _) (h.hw 0 5)))
        (leaf2_11_22 alphaLu
          (hoh _) (fp5 betaBus tagPubIo hp0j (h.hw 0 0) (h.hw 0 1) (h.hw 0 2) (h.hw 0 3))
          (hoh _) (fp6 betaBus tagB2Out (h.hw 1 5) (h.hw 1 4) (h.hw 0 0) (h.hw 0 1) (h.hw 0 2) (h.hw 0 3)))
        (leaf2_11_22 alphaLu
          (hoh _) (fp6 betaBus tagB2Call hfour (h.hw 1 5) (hasDegE_add (h.hw 1 18) (h.hw 1 6))
            (h.hw 1 19) (h.hw 3 0) (h.hw 2 0))
          (hoh _) (fp5 betaBus tagB2MerkleCall hfour (h.hw 2 5) (h.hw 2 0) (h.hw 2 1) (d1_c _)))
        (leaf1_11_22 alphaLu (hoh _)
          (fp7 betaBus tagPackCall hfour (d1_c _) (h.hw 1 6) (h.hw 2 0) (h.hw 1 5) (d1_c _) (d1_c _)))
        (leaf2_11_22 alphaLu
          (hoh _) (fp7 betaBus tagPackCall hfour (d1_c _) (h.hw 2 0) (h.hw 2 1) (h.hw 2 2) (h.hw 2 3) (h.hw 1 5))
          (hoh _) (fp7 betaBus tagPackCall hfour (h.hw 1 18) (h.hw 1 5) (d1_c _) (h.hw 1 12) (h.hw 1 13) (d1_c _)))
        (leaf2_11_22 alphaLu
          hisSib (fp7 betaBus tagPackCall hfour (d1_c _) (h.hw 0 0) (h.hw 0 1) (h.hw 0 2) (h.hw 0 3) hpbSib)
          hisSib (fp7 betaBus tagPackCall (hasDegE_add hfour (d1_c _)) (d1_c _)
            (h.hw 0 4) (h.hw 0 5) (h.hw 0 6) (h.hw 0 7) (hasDegE_add hpbSib (d1_c _))))
        (leaf1_11_22 alphaLu (hoh _)
          (fp5 betaBus tagB2MerkleCall (hasDegE_add hfour (d1_c _)) (h.hw 2 5) (h.hw 2 0) (h.hw 2 0)
            (hasDegE_add (d1_c _) (h.hw 1 19))))
        (leaf1_22 alphaLu (hasDegE_neg (hasDegE_mul (hoh _) (h.hw 3 0)))
          (d2_of_1 (fp6 betaBus tagExt5Bus hp0j (h.hw 2 0) (h.hw 2 1) (h.hw 2 2) (h.hw 2 3) (h.hw 2 4))))
        (leaf2_11_22 alphaLu
          (hoh _) (fp6 betaBus tagExt5Bus hp0j (h.hw 0 0) (h.hw 0 1) (h.hw 0 2) (h.hw 0 3) (h.hw 0 4))
          (hoh _) (fp3 betaBus tagXor (h.hw 0 6) (d1_c _) (hasDegE_add (h.hw 0 6) (d1_c _)))))

end AllModes

/-! ## 3. Top-Level Exported `HasCoordDeg 4` Theorems & Strict Axiom Fences -/

/-- **Exact `HasCoordDeg 4` for `evalCore16LogupLeaves` (ALL 17 modes, BOTH Transparent & ZK!):** -/
theorem evalCore16LogupLeaves_hasCoordDeg_four {n mHi : ℕ}
    (alphaLu betaBus : GoldilocksExt5) (rSlot : Fin 4 → Fp5Model)
    (xHi : (Fin n → Fp5Model) → Array GoldilocksExt5)
    (w : (Fin n → Fp5Model) → MacroRow GoldilocksExt5)
    (sIn : (Fin n → Fp5Model) → ShiftIn GoldilocksExt5)
    (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasCoordDeg 4 (fun x => Multilinear.mleEval
      (fun b : Fin 4 → Bool =>
        ((coreModes16 alphaLu betaBus (xHi x) (w x) (sIn x)).toList.map
          fun p => p.1.toModel * (p.2[natOfBits b]!.1.toModel)).sum) rSlot) ∧
    HasCoordDeg 4 (fun x => Multilinear.mleEval
      (fun b : Fin 4 → Bool =>
        ((coreModes16 alphaLu betaBus (xHi x) (w x) (sIn x)).toList.map
          fun p => p.1.toModel * (p.2[natOfBits b]!.2.toModel)).sum) rSlot) := by
  have hsT : HasDegE 1 (fun x => selTCore (w x)) := by
    unfold selTCore
    exact hasDegE_sub' (hasDegE_sub' (hasDegE_sub' (d1_c _) (h.hw 3 16)) (h.hw 3 17)) (h.hw 3 19)
  have hsLutSub : HasDegE 1 (fun x => selSubLut (w x)) := by
    unfold selSubLut selTSubSum
    exact hasDegE_sub' (d1_c _)
      (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add'
      (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add'
        (h.hw 3 3) (h.hw 3 4)) (h.hw 3 5)) (h.hw 3 6)) (h.hw 3 7)) (h.hw 3 8))
        (h.hw 3 9)) (h.hw 3 10)) (h.hw 3 11)) (h.hw 3 12)) (h.hw 3 13)) (h.hw 3 14)) (h.hw 3 15))
  let ms : List (((Fin n → Fp5Model) → GoldilocksExt5) ×
                 ((Fin n → Fp5Model) → Array (GoldilocksExt5 × GoldilocksExt5))) :=
    [ (fun x => selG (w x), fun x => gCallLeaves alphaLu betaBus (xHi x) (w x) (sIn x)),
      (fun x => selBInit (w x), fun x => b2InitLeaves alphaLu betaBus (xHi x) (w x)),
      (fun x => selBFin (w x), fun x => b2FinLeaves alphaLu betaBus (xHi x) (w x) (sIn x)),
      (fun x => (selTCore (w x)).mul (selSubLut (w x)), fun x => tableLeaves alphaLu betaBus (xHi x) (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨0, by decide⟩), fun x => cpuAluLeaves alphaLu betaBus (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨1, by decide⟩), fun x => cpuMemExtLeaves alphaLu betaBus (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨2, by decide⟩), fun x => cpuIoLeaves alphaLu betaBus (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨3, by decide⟩), fun x => sRomLeaves alphaLu betaBus (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨4, by decide⟩), fun x => sMemLeaves alphaLu betaBus (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨5, by decide⟩), fun x => msgScheduleLeaves ⟨0, by decide⟩ alphaLu betaBus (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨6, by decide⟩), fun x => msgScheduleLeaves ⟨1, by decide⟩ alphaLu betaBus (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨7, by decide⟩), fun x => msgScheduleLeaves ⟨2, by decide⟩ alphaLu betaBus (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨8, by decide⟩), fun x => msgScheduleLeaves ⟨3, by decide⟩ alphaLu betaBus (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨9, by decide⟩), fun x => dMerkleLeaves alphaLu betaBus (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨10, by decide⟩), fun x => dPackLeaves alphaLu betaBus (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨11, by decide⟩), fun x => dChainLeaves alphaLu betaBus (w x)),
      (fun x => (selTCore (w x)).mul (selTSub (w x) ⟨12, by decide⟩), fun x => dPubLeaves alphaLu betaBus (w x)) ]
  have hms := modes16_hasCoordDeg (d := 4) ms rSlot (by
    intro m hm
    simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 3, 3, by decide, by decide, h.hw 3 16, gCallLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨1, 3, 3, by decide, by decide, h.hw 3 17, b2InitLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨1, 3, 3, by decide, by decide, h.hw 3 19, b2FinLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT hsLutSub, tableLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), cpuAluLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), cpuMemExtLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), cpuIoLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), sRomLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), sMemLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), msgScheduleLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn ⟨0, by decide⟩ h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), msgScheduleLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn ⟨1, by decide⟩ h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), msgScheduleLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn ⟨2, by decide⟩ h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), msgScheduleLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn ⟨3, by decide⟩ h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), dMerkleLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), dPackLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), dChainLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), dPubLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩)
  exact hms

/-- **Exact `HasCoordDeg 4` for `evalWhirVer16LogupLeaves` (ALL 19 modes, BOTH Transparent & ZK!):** -/
theorem evalWhirVer16LogupLeaves_hasCoordDeg_four {n mHi : ℕ}
    (phaseTable : Array PhaseEntry) (alphaLu betaBus : GoldilocksExt5) (rSlot : Fin 4 → Fp5Model)
    (xHi : (Fin n → Fp5Model) → Array GoldilocksExt5)
    (w : (Fin n → Fp5Model) → MacroRow GoldilocksExt5)
    (sIn : (Fin n → Fp5Model) → ShiftIn GoldilocksExt5)
    (h : OuterInputsDeg1 xHi w sIn mHi) :
    HasCoordDeg 4 (fun x => Multilinear.mleEval
      (fun b : Fin 4 → Bool =>
        ((whirVerModes16 phaseTable alphaLu betaBus (xHi x) (w x) (sIn x)).toList.map
          fun p => p.1.toModel * (p.2[natOfBits b]!.1.toModel)).sum) rSlot) ∧
    HasCoordDeg 4 (fun x => Multilinear.mleEval
      (fun b : Fin 4 → Bool =>
        ((whirVerModes16 phaseTable alphaLu betaBus (xHi x) (w x) (sIn x)).toList.map
          fun p => p.1.toModel * (p.2[natOfBits b]!.2.toModel)).sum) rSlot) := by
  have hsT : HasDegE 1 (fun x => selT (w x)) := by
    unfold selT
    exact hasDegE_sub' (hasDegE_sub' (hasDegE_sub' (hasDegE_sub' (d1_c _) (h.hw 3 16))
      (h.hw 3 17)) (h.hw 3 18)) (h.hw 3 19)
  have hsLutSub : HasDegE 1 (fun x => selWhirVerLut (w x)) := by
    unfold selWhirVerLut selWhirVerSubSum
    exact hasDegE_sub' (d1_c _)
      (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add'
      (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add'
      (hasDegE_add' (h.hw 3 2) (h.hw 3 3)) (h.hw 3 4)) (h.hw 3 5)) (h.hw 3 6)) (h.hw 3 7))
        (h.hw 3 8)) (h.hw 3 9)) (h.hw 3 10)) (h.hw 3 11)) (h.hw 3 12)) (h.hw 3 13))
        (h.hw 3 14)) (h.hw 3 15))
  let ms : List (((Fin n → Fp5Model) → GoldilocksExt5) ×
                 ((Fin n → Fp5Model) → Array (GoldilocksExt5 × GoldilocksExt5))) :=
    [ (fun x => selG (w x), fun x => gCallLeaves alphaLu betaBus (xHi x) (w x) (sIn x)),
      (fun x => selBInit (w x), fun x => b2InitLeaves alphaLu betaBus (xHi x) (w x)),
      (fun x => selBFin (w x), fun x => b2FinLeaves alphaLu betaBus (xHi x) (w x) (sIn x)),
      (fun x => selE (w x), fun x => ext5DagLeaves alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerLut (w x)), fun x => whirVerTableLeaves alphaLu betaBus (xHi x) phaseTable (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨0, by decide⟩), fun x => fsmMathALeaves alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨1, by decide⟩), fun x => fsmMerkleLeaves alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨2, by decide⟩), fun x => fsmMathBLeaves alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨3, by decide⟩), fun x => fsmChLeaves alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨4, by decide⟩), fun x => sDagAuthLeaves alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨5, by decide⟩), fun x => sMemLeaves alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨6, by decide⟩), fun x => msgScheduleLeaves ⟨0, by decide⟩ alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨7, by decide⟩), fun x => msgScheduleLeaves ⟨1, by decide⟩ alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨8, by decide⟩), fun x => msgScheduleLeaves ⟨2, by decide⟩ alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨9, by decide⟩), fun x => msgScheduleLeaves ⟨3, by decide⟩ alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨10, by decide⟩), fun x => whirVerDMerkleLeaves alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨11, by decide⟩), fun x => dPackLeaves alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨12, by decide⟩), fun x => dChainLeaves alphaLu betaBus (w x)),
      (fun x => (selT (w x)).mul (selWhirVerSub (w x) ⟨13, by decide⟩), fun x => dPubLeaves alphaLu betaBus (w x)) ]
  have hms := modes16_hasCoordDeg (d := 4) ms rSlot (by
    intro m hm
    simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 3, 3, by decide, by decide, h.hw 3 16, gCallLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨1, 3, 3, by decide, by decide, h.hw 3 17, b2InitLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨1, 3, 3, by decide, by decide, h.hw 3 19, b2FinLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨1, 3, 3, by decide, by decide, h.hw 3 18, ext5DagLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · refine ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT hsLutSub, ?_⟩
      dsimp only
      exact whirVerTableLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn phaseTable h
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), fsmMathALeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), fsmMerkleLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), fsmMathBLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), fsmChLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), sDagAuthLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), sMemLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), msgScheduleLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn ⟨0, by decide⟩ h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), msgScheduleLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn ⟨1, by decide⟩ h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), msgScheduleLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn ⟨2, by decide⟩ h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), msgScheduleLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn ⟨3, by decide⟩ h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), whirVerDMerkleLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), dPackLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), dChainLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩
    · exact ⟨2, 2, 2, by decide, by decide, hasDegE_mul hsT (h.hw 3 _), dPubLeaves_hasLeaves16Deg alphaLu betaBus xHi w sIn h⟩)
  exact hms

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.evalCore16LogupLeaves_hasCoordDeg_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evalCore16LogupLeaves_hasCoordDeg_four

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.evalWhirVer16LogupLeaves_hasCoordDeg_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evalWhirVer16LogupLeaves_hasCoordDeg_four

end Cryptix.CertiWHIR.Exec.TraceExtract
