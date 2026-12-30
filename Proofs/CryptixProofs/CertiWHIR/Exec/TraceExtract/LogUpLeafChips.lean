import CryptixProofs.CertiWHIR.Exec.TraceExtract.LogUpLeafBase

/-!
# Boundary 1, Stage 1E-b: Sub-Mode 16-Leaf Bus Matching (`CoreChipAir` v2 & `WhirVerAir`)
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ### `CoreChipAir` v2 `s_T` Sub-Modes (`s_CpuAlu`, `s_CpuMemExt`, `s_CpuIo`, `s_Rom`, `s_Mem`, `s_M0..3`, `d_*`) -/

def cpuSharedBusItems (w : MacroRow Goldilocks) (eCur eNext : Fin 5 → Goldilocks) : List GlBusItem :=
  [(-1, tagCpuExec, [w 1 0, w 1 1, w 1 2, w 1 3, w 1 4, w 1 5, eCur 0, eCur 1, eCur 2, eCur 3, eCur 4]),
   (1, tagCpuExec, [w 1 11, w 1 6, w 1 7, w 1 8, w 1 9, w 1 10, eNext 0, eNext 1, eNext 2, eNext 3, eNext 4]),
   (1, tagRom, [w 1 1, w 1 15, w 1 16, w 1 17, w 1 18, w 1 19]),
   (1, tagXor, [w 1 12, 0, w 1 12]),
   (1, tagXor, [w 1 13, 0, w 1 13]),
   (1, tagXor, [w 1 14, 0, w 1 14])]

private theorem cpuSharedLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks)
    {eCurE eNextE : Fin 5 → GoldilocksExt5} {eCurG eNextG : Fin 5 → Goldilocks}
    (heC : ∀ k, (eCurE k).toModel = glM (eCurG k)) (heN : ∀ k, (eNextE k).toModel = glM (eNextG k)) :
    ArrayMatchesBus alphaLu betaBus
      (cpuSharedLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w) eCurE eNextE)
      3 (cpuSharedBusItems w eCurG eNextG) := by
  unfold cpuSharedLeaves cpuSharedBusItems
  exact am_arr3
    (leafMatches_two alphaLu betaBus
      (im11 (mNeg m1) mE mE mE mE mE mE (heC 0) (heC 1) (heC 2) (heC 3) (heC 4))
      (im11 m1 mE mE mE mE mE mE (heN 0) (heN 1) (heN 2) (heN 3) (heN 4)))
    (leafMatches_two alphaLu betaBus
      (im6 m1 mE mE mE mE mE mE) (im3 m1 mE m0 mE))
    (leafMatches_two alphaLu betaBus
      (im3 m1 mE m0 mE) (im3 m1 mE m0 mE))

def cpuAluBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  cpuSharedBusItems w (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)

theorem cpuAluBusItems_bounds (w : MacroRow Goldilocks) :
    (cpuAluBusItems w).length ≤ 35 ∧ ∀ it ∈ cpuAluBusItems w, it.2.2.length ≤ 11 := by
  unfold cpuAluBusItems cpuSharedBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cpuAluLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (cpuAluLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (cpuAluBusItems w) := by
  unfold cpuAluLeaves cpuAluBusItems
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (cpuSharedLeaves_matches alphaLu betaBus w (fun _ => mE) (fun _ => mE))
      (arrayMatches_replicate_empty alphaLu betaBus 13))
    (by decide) (by simp only [List.append_nil])

def cpuMemExtBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let fb : Fin 5 → Goldilocks := fun k => w 0 ⟨5 + k.val, by omega⟩
  let fo : Fin 5 → Goldilocks := fun k => w 0 ⟨15 + k.val, by omega⟩
  let ec : Fin 5 → Goldilocks := fun k => w 2 ⟨k.val, by omega⟩
  let meOh : Fin 8 → Goldilocks := fun k => w 2 ⟨9 + k.val, by omega⟩
  let cMemEn := meOh 0 + meOh 1 + meOh 2 + (meOh 3 + meOh 4)
  let cMemWr := meOh 1
  let addr := w 1 3 + w 1 19
  let tsNew := w 1 0 + 1
  cpuSharedBusItems w ec fo ++
    [(-cMemEn, tagMem, [addr, w 2 5, fb 0, fb 1, fb 2, fb 3, fb 4]),
     (cMemEn - cMemWr, tagMem, [addr, tsNew, fb 0, fb 1, fb 2, fb 3, fb 4]),
     (cMemWr, tagMem, [addr, tsNew, ec 0, ec 1, ec 2, ec 3, ec 4]),
     (cMemEn, tagXor, [w 2 6, 0, w 2 6]),
     (cMemEn, tagXor, [w 2 7, 0, w 2 7]),
     (cMemEn, tagXor, [w 2 8, 0, w 2 8])]

theorem cpuMemExtBusItems_bounds (w : MacroRow Goldilocks) :
    (cpuMemExtBusItems w).length ≤ 35 ∧ ∀ it ∈ cpuMemExtBusItems w, it.2.2.length ≤ 11 := by
  unfold cpuMemExtBusItems cpuSharedBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

theorem cpuMemExtLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (cpuMemExtLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (cpuMemExtBusItems w) := by
  unfold cpuMemExtLeaves cpuMemExtBusItems
  have hEn := mAdd (mAdd (mAdd (mE (b := w 2 9)) (mE (b := w 2 10))) (mE (b := w 2 11)))
    (mAdd (mE (b := w 2 12)) (mE (b := w 2 13)))
  have hAddr := mAdd (mE (b := w 1 3)) (mE (b := w 1 19))
  have hTs := mAdd (mE (b := w 1 0)) m1
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus
        (cpuSharedLeaves_matches alphaLu betaBus w (fun _ => mE) (fun _ => mE))
        (am_arr4
          (leafMatches_one alphaLu betaBus (im7 (mNeg hEn) hAddr mE mE mE mE mE mE))
          (leafMatches_two alphaLu betaBus
            (im7 (mSub hEn mE) hAddr hTs mE mE mE mE mE)
            (im7 mE hAddr hTs mE mE mE mE mE))
          (leafMatches_two alphaLu betaBus (im3 hEn mE m0 mE) (im3 hEn mE m0 mE))
          (leafMatches_one alphaLu betaBus (im3 hEn mE m0 mE))))
      (arrayMatches_replicate_empty alphaLu betaBus 9))
    (by decide) (by simp only [List.append_nil, List.cons_append, List.nil_append]; rfl)

def cpuIoBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let ec : Fin 5 → Goldilocks := fun k => w 0 ⟨k.val, by omega⟩
  cpuSharedBusItems w ec ec ++
    [(w 2 0, tagPubIo, [w 1 3 + w 1 19, w 1 7, w 1 8, w 1 9, w 1 10]),
     (w 2 1, tagB2Call, [w 1 0, w 1 2, w 1 3, w 1 4, w 1 17, w 1 5]),
     (w 2 2, tagB2MerkleCall, [w 1 0, w 1 2, w 1 3, w 1 4, w 1 17]),
     (w 2 3, tagPackCall, [w 1 0, 0, w 1 3, w 1 4, w 1 2, 0, 0]),
     (w 2 4, tagPackCall, [w 1 0, Goldilocks.ofNat 4, w 1 2, w 1 3, w 1 4, w 1 5, w 0 0]),
     (w 2 5, tagPackCall, [w 1 0, Goldilocks.ofNat 5, w 1 2, w 1 3, 0, 0, 0]),
     (w 2 6, tagB2Out, [w 1 2, w 1 17, w 1 7, w 1 8, w 1 9, w 1 10]),
     (w 2 7, tagPackCall, [w 1 0, w 1 17, w 1 2, 0, w 1 7, w 1 8, 0])]

theorem cpuIoBusItems_bounds (w : MacroRow Goldilocks) :
    (cpuIoBusItems w).length ≤ 35 ∧ ∀ it ∈ cpuIoBusItems w, it.2.2.length ≤ 11 := by
  unfold cpuIoBusItems cpuSharedBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

theorem cpuIoLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (cpuIoLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (cpuIoBusItems w) := by
  unfold cpuIoLeaves cpuIoBusItems
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus
        (cpuSharedLeaves_matches alphaLu betaBus w (fun _ => mE) (fun _ => mE))
        (am_arr8
          (leafMatches_one alphaLu betaBus (im5 mE (mAdd mE mE) mE mE mE mE))
          (leafMatches_one alphaLu betaBus (im6 mE mE mE mE mE mE mE))
          (leafMatches_one alphaLu betaBus (im5 mE mE mE mE mE mE))
          (leafMatches_one alphaLu betaBus (im7 mE mE m0 mE mE mE m0 m0))
          (leafMatches_one alphaLu betaBus (im7 mE mE (mN 4) mE mE mE mE mE))
          (leafMatches_one alphaLu betaBus (im7 mE mE (mN 5) mE mE m0 m0 m0))
          (leafMatches_one alphaLu betaBus (im6 mE mE mE mE mE mE mE))
          (leafMatches_one alphaLu betaBus (im7 mE mE mE mE m0 mE mE m0))))
      (arrayMatches_replicate_empty alphaLu betaBus 5))
    (by decide) (by simp only [List.append_nil, List.cons_append, List.nil_append]; rfl)

def sRomBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let ib : Fin 8 → Goldilocks := fun j => w 1 ⟨j.val, by omega⟩
  let xorBytes : Array Goldilocks :=
    #[w 0 1, w 0 2, w 0 9, w 0 10, w 0 11, w 0 12,
      ib 0, ib 1, ib 2, ib 3, ib 4, ib 5, ib 6, ib 7]
  let xorIts : List GlBusItem := (List.finRange 7).flatMap fun s =>
    [(1, tagXor, [xorBytes[2 * s.val]!, 0, xorBytes[2 * s.val]!]),
     (1, tagXor, [xorBytes[2 * s.val + 1]!, 0, xorBytes[2 * s.val + 1]!])]
  let w0Lo := w 0 9 + Goldilocks.ofNat 256 * w 0 10 + Goldilocks.ofNat 65536 * w 0 11 +
    Goldilocks.ofNat 16777216 * w 0 12
  let immLo := lo32 ib
  let immHi := hi32 ib
  let immVal := immLo + Goldilocks.ofNat (2 ^ 32) * immHi
  let pairId := Goldilocks.ofNat 8 * w 0 3 + w 0 5
  xorIts ++
    [(-1, tagRomChain, [w 0 0]),
     (1, tagRomChain, [w 0 0 + 1]),
     (1, tagRomBlkAuth, [w 0 3, w 0 4]),
     (-(Goldilocks.ofNat 4), tagU64Pack, [pairId, w0Lo, w 0 0, immLo, immHi]),
     (-(w 0 13), tagRom, [w 0 0, w 0 9, w 0 10, w 0 11, w 0 12, immVal])]

theorem sRomBusItems_bounds (w : MacroRow Goldilocks) :
    (sRomBusItems w).length ≤ 35 ∧ ∀ it ∈ sRomBusItems w, it.2.2.length ≤ 11 := by
  unfold sRomBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl | rfl | rfl) <;> simp

theorem sRomLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (sRomLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (sRomBusItems w) := by
  unfold sRomLeaves sRomBusItems
  have hxb : ∀ (idx : ℕ), idx < 14 →
      ((#[mapMacroRow GoldilocksExt5.embed w 0 1, mapMacroRow GoldilocksExt5.embed w 0 2,
          mapMacroRow GoldilocksExt5.embed w 0 9, mapMacroRow GoldilocksExt5.embed w 0 10,
          mapMacroRow GoldilocksExt5.embed w 0 11, mapMacroRow GoldilocksExt5.embed w 0 12,
          mapMacroRow GoldilocksExt5.embed w 1 0, mapMacroRow GoldilocksExt5.embed w 1 1,
          mapMacroRow GoldilocksExt5.embed w 1 2, mapMacroRow GoldilocksExt5.embed w 1 3,
          mapMacroRow GoldilocksExt5.embed w 1 4, mapMacroRow GoldilocksExt5.embed w 1 5,
          mapMacroRow GoldilocksExt5.embed w 1 6, mapMacroRow GoldilocksExt5.embed w 1 7])[idx]!).toModel =
      glM ((#[w 0 1, w 0 2, w 0 9, w 0 10, w 0 11, w 0 12,
          w 1 0, w 1 1, w 1 2, w 1 3, w 1 4, w 1 5, w 1 6, w 1 7])[idx]!) := fun idx hidx => by
    match idx with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => exact mE
    | _ + 14 => omega
  have hlo := lo32_embed_toModel (fun j : Fin 8 => w 1 ⟨j.val, by omega⟩)
  have hhi := hi32_embed_toModel (fun j : Fin 8 => w 1 ⟨j.val, by omega⟩)
  have hw0Lo := mAdd (mAdd (mAdd (mE (b := w 0 9)) (mMul (mN 256) (mE (b := w 0 10))))
    (mMul (mN 65536) (mE (b := w 0 11)))) (mMul (mN 16777216) (mE (b := w 0 12)))
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus
        (arrayMatches_ofFn alphaLu betaBus 7 _ _ fun s =>
          leafMatches_two alphaLu betaBus
            (im3 m1 (hxb (2 * s.val) (by omega)) m0 (hxb (2 * s.val) (by omega)))
            (im3 m1 (hxb (2 * s.val + 1) (by omega)) m0 (hxb (2 * s.val + 1) (by omega))))
        (am_arr4
          (leafMatches_two alphaLu betaBus (im1 (mNeg m1) mE) (im1 m1 (mAdd mE m1)))
          (leafMatches_one alphaLu betaBus (im2 m1 mE mE))
          (leafMatches_one alphaLu betaBus (im5 (mNeg (mN 4)) (mAdd (mMul (mN 8) mE) mE) hw0Lo mE hlo hhi))
          (leafMatches_one alphaLu betaBus (im6 (mNeg mE) mE mE mE mE mE (mAdd hlo (mMul (mN (2 ^ 32)) hhi))))))
      (arrayMatches_replicate_empty alphaLu betaBus 5))
    (by decide) (by simp only [List.append_nil, List.cons_append, List.nil_append]; rfl)

def sMemBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  [(-1, tagMemInit, [w 0 0]),
   (1, tagMemInit, [w 0 0 + 1]),
   (1, tagMem, [w 0 0, 0, 0, 0, 0, 0, 0]),
   (-1, tagMem, [w 0 0, w 0 3, w 0 7, w 0 8, w 0 9, w 0 10, w 0 11]),
   (1, tagXor, [w 0 1, 0, w 0 1]),
   (1, tagXor, [w 0 2, 0, w 0 2]),
   (1, tagXor, [w 0 4, 0, w 0 4]),
   (1, tagXor, [w 0 5, 0, w 0 5]),
   (1, tagXor, [w 0 6, 0, w 0 6])]

theorem sMemBusItems_bounds (w : MacroRow Goldilocks) :
    (sMemBusItems w).length ≤ 35 ∧ ∀ it ∈ sMemBusItems w, it.2.2.length ≤ 11 := by
  unfold sMemBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem sMemLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (sMemLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (sMemBusItems w) := by
  unfold sMemLeaves sMemBusItems
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (am_arr5
        (leafMatches_two alphaLu betaBus (im1 (mNeg m1) mE) (im1 m1 (mAdd mE m1)))
        (leafMatches_two alphaLu betaBus (im7 m1 mE m0 m0 m0 m0 m0 m0) (im7 (mNeg m1) mE mE mE mE mE mE mE))
        (leafMatches_two alphaLu betaBus (im3 m1 mE m0 mE) (im3 m1 mE m0 mE))
        (leafMatches_two alphaLu betaBus (im3 m1 mE m0 mE) (im3 m1 mE m0 mE))
        (leafMatches_one alphaLu betaBus (im3 m1 mE m0 mE)))
      (arrayMatches_replicate_empty alphaLu betaBus 11))
    (by decide) (by simp only [List.append_nil, List.cons_append, List.nil_append])

def msgScheduleBusItems (q : Fin 4) (w : MacroRow Goldilocks) : List GlBusItem :=
  let hInit := w 2 0
  let mLo := fun idx : Fin 16 => w 0 ⟨idx.val, by omega⟩
  let mHi := fun idx : Fin 16 => w 1 ⟨idx.val, by omega⟩
  let msgIts : List GlBusItem := (List.finRange 12).flatMap fun j =>
    let dr := j.val / 4; let rem := j.val % 4; let step := rem / 2; let pairIdx := rem % 2
    let r := 3 * q.val + dr
    let hStep := hInit + Goldilocks.ofNat (2 * r + 1 + step)
    let l0 := 2 * pairIdx; let l1 := 2 * pairIdx + 1
    let idx0x := blake2bSigma r (8 * step + 2 * l0)
    let idx0y := blake2bSigma r (8 * step + 2 * l0 + 1)
    let idx1x := blake2bSigma r (8 * step + 2 * l1)
    let idx1y := blake2bSigma r (8 * step + 2 * l1 + 1)
    [(-1, tagMsgPair, [hStep, Goldilocks.ofNat l0, mLo idx0x, mHi idx0x, mLo idx0y, mHi idx0y]),
     (-1, tagMsgPair, [hStep, Goldilocks.ofNat l1, mLo idx1x, mHi idx1x, mLo idx1y, mHi idx1y])]
  let packIts : List GlBusItem := (List.finRange 4).flatMap fun k =>
    let p0 := 2 * k.val; let p1 := 2 * k.val + 1
    let w0a : Fin 16 := ⟨2 * p0, by omega⟩; let w0b : Fin 16 := ⟨2 * p0 + 1, by omega⟩
    let w1a : Fin 16 := ⟨2 * p1, by omega⟩; let w1b : Fin 16 := ⟨2 * p1 + 1, by omega⟩
    [(1, tagU64Pack, [Goldilocks.ofNat 8 * hInit + Goldilocks.ofNat p0, mLo w0a, mHi w0a, mLo w0b, mHi w0b]),
     (1, tagU64Pack, [Goldilocks.ofNat 8 * hInit + Goldilocks.ofNat p1, mLo w1a, mHi w1a, mLo w1b, mHi w1b])]
  msgIts ++ packIts

theorem msgScheduleBusItems_bounds (q : Fin 4) (w : MacroRow Goldilocks) :
    (msgScheduleBusItems q w).length ≤ 35 ∧ ∀ it ∈ msgScheduleBusItems q w, it.2.2.length ≤ 11 := by
  unfold msgScheduleBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩ <;> simp

theorem msgScheduleLeaves_matches (q : Fin 4) (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (msgScheduleLeaves q alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (msgScheduleBusItems q w) := by
  unfold msgScheduleLeaves msgScheduleBusItems
  exact arrayMatches_congr_len alphaLu betaBus (by decide)
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_ofFn alphaLu betaBus 12 _ _ fun _ =>
        leafMatches_two alphaLu betaBus
          (im6 (mNeg m1) (mAdd mE (mN _)) (mN _) mE mE mE mE)
          (im6 (mNeg m1) (mAdd mE (mN _)) (mN _) mE mE mE mE))
      (arrayMatches_ofFn alphaLu betaBus 4 _ _ fun _ =>
        leafMatches_two alphaLu betaBus
          (im5 m1 (mAdd (mMul (mN 8) mE) (mN _)) mE mE mE mE)
          (im5 m1 (mAdd (mMul (mN 8) mE) (mN _)) mE mE mE mE)))

def dMerkleBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let hLeft := w 2 0; let hRight := w 2 1; let hNode := w 2 2; let isV7 := w 2 3; let callId := w 2 4
  let omV7 := (1 : Goldilocks) - isV7
  let h0Whir := digest64Words (blake2bDomainH0 5)
  let h0V7 := digest64Words (blake2bDomainH0 11)
  let pLeft : List GlBusItem := (List.finRange 2).flatMap fun s =>
    let l0 := 2 * s.val; let l1 := 2 * s.val + 1
    [(1, tagB2Out, [hLeft, Goldilocks.ofNat l0, w 0 ⟨l0, by omega⟩, w 0 ⟨8 + l0, by omega⟩, w 0 ⟨4 + l0, by omega⟩, w 0 ⟨12 + l0, by omega⟩]),
     (1, tagB2Out, [hLeft, Goldilocks.ofNat l1, w 0 ⟨l1, by omega⟩, w 0 ⟨8 + l1, by omega⟩, w 0 ⟨4 + l1, by omega⟩, w 0 ⟨12 + l1, by omega⟩])]
  let pRight : List GlBusItem := (List.finRange 2).flatMap fun s =>
    let l0 := 2 * s.val; let l1 := 2 * s.val + 1
    [(1, tagB2Out, [hRight, Goldilocks.ofNat l0, w 1 ⟨l0, by omega⟩, w 1 ⟨8 + l0, by omega⟩, w 1 ⟨4 + l0, by omega⟩, w 1 ⟨12 + l0, by omega⟩]),
     (1, tagB2Out, [hRight, Goldilocks.ofNat l1, w 1 ⟨l1, by omega⟩, w 1 ⟨8 + l1, by omega⟩, w 1 ⟨4 + l1, by omega⟩, w 1 ⟨12 + l1, by omega⟩])]
  let t128 := Goldilocks.ofNat 128
  let pIn : List GlBusItem := (List.finRange 4).flatMap fun l =>
    let wW0 := h0Whir[l.val]!; let wV0 := h0V7[l.val]!
    let wW4 := h0Whir[4 + l.val]!; let wV4 := h0V7[4 + l.val]!
    let lo0 := omV7 * Goldilocks.ofNat (wW0.toNat % 2 ^ 32) + isV7 * Goldilocks.ofNat (wV0.toNat % 2 ^ 32)
    let hi0 := omV7 * Goldilocks.ofNat (wW0.toNat / 2 ^ 32) + isV7 * Goldilocks.ofNat (wV0.toNat / 2 ^ 32)
    let lo4 := omV7 * Goldilocks.ofNat (wW4.toNat % 2 ^ 32) + isV7 * Goldilocks.ofNat (wV4.toNat % 2 ^ 32)
    let hi4 := omV7 * Goldilocks.ofNat (wW4.toNat / 2 ^ 32) + isV7 * Goldilocks.ofNat (wV4.toNat / 2 ^ 32)
    [(-1, tagB2In, [hNode, Goldilocks.ofNat l.val, 0, lo0, hi0, t128, 1]),
     (-1, tagB2In, [hNode, Goldilocks.ofNat l.val, 1, lo4, hi4, t128, 1])]
  let neg4 := -(Goldilocks.ofNat 4)
  let pbase := Goldilocks.ofNat 8 * hNode
  let pMsgL : List GlBusItem := (List.finRange 2).flatMap fun s =>
    let p0 := 2 * s.val; let p1 := 2 * s.val + 1
    [(neg4, tagU64Pack, [pbase + Goldilocks.ofNat p0, w 0 ⟨2 * p0, by omega⟩, w 0 ⟨8 + 2 * p0, by omega⟩, w 0 ⟨2 * p0 + 1, by omega⟩, w 0 ⟨8 + 2 * p0 + 1, by omega⟩]),
     (neg4, tagU64Pack, [pbase + Goldilocks.ofNat p1, w 0 ⟨2 * p1, by omega⟩, w 0 ⟨8 + 2 * p1, by omega⟩, w 0 ⟨2 * p1 + 1, by omega⟩, w 0 ⟨8 + 2 * p1 + 1, by omega⟩])]
  let pMsgR : List GlBusItem := (List.finRange 2).flatMap fun s =>
    let p0 := 2 * s.val; let p1 := 2 * s.val + 1
    [(neg4, tagU64Pack, [pbase + Goldilocks.ofNat (4 + p0), w 1 ⟨2 * p0, by omega⟩, w 1 ⟨8 + 2 * p0, by omega⟩, w 1 ⟨2 * p0 + 1, by omega⟩, w 1 ⟨8 + 2 * p0 + 1, by omega⟩]),
     (neg4, tagU64Pack, [pbase + Goldilocks.ofNat (4 + p1), w 1 ⟨2 * p1, by omega⟩, w 1 ⟨8 + 2 * p1, by omega⟩, w 1 ⟨2 * p1 + 1, by omega⟩, w 1 ⟨8 + 2 * p1 + 1, by omega⟩])]
  pLeft ++ pRight ++ pIn ++ pMsgL ++ pMsgR ++ [(-1, tagB2MerkleCall, [callId, hNode, hLeft, hRight, isV7])]

theorem dMerkleBusItems_bounds (w : MacroRow Goldilocks) :
    (dMerkleBusItems w).length ≤ 35 ∧ ∀ it ∈ dMerkleBusItems w, it.2.2.length ≤ 11 := by
  unfold dMerkleBusItems
  generalize digest64Words (blake2bDomainH0 5) = h0Whir
  generalize digest64Words (blake2bDomainH0 11) = h0V7
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | rfl <;> simp

theorem dMerkleLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (dMerkleLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (dMerkleBusItems w) := by
  unfold dMerkleLeaves dMerkleBusItems
  generalize digest64Words (blake2bDomainH0 5) = h0Whir
  generalize digest64Words (blake2bDomainH0 11) = h0V7
  have hom := mSub m1 (mE (b := w 2 3))
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus (arrayMatches_append alphaLu betaBus
        (arrayMatches_append alphaLu betaBus (arrayMatches_append alphaLu betaBus
          (arrayMatches_append alphaLu betaBus
            (arrayMatches_ofFn alphaLu betaBus 2 _ _ fun _ =>
              leafMatches_two alphaLu betaBus (im6 m1 mE (mN _) mE mE mE mE) (im6 m1 mE (mN _) mE mE mE mE))
            (arrayMatches_ofFn alphaLu betaBus 2 _ _ fun _ =>
              leafMatches_two alphaLu betaBus (im6 m1 mE (mN _) mE mE mE mE) (im6 m1 mE (mN _) mE mE mE mE)))
          (arrayMatches_ofFn alphaLu betaBus 4 _ _ fun _ =>
            leafMatches_two alphaLu betaBus
              (im7 (mNeg m1) mE (mN _) m0 (mAdd (mMul hom (mN _)) (mMul mE (mN _))) (mAdd (mMul hom (mN _)) (mMul mE (mN _))) (mN 128) m1)
              (im7 (mNeg m1) mE (mN _) m1 (mAdd (mMul hom (mN _)) (mMul mE (mN _))) (mAdd (mMul hom (mN _)) (mMul mE (mN _))) (mN 128) m1)))
        (arrayMatches_ofFn alphaLu betaBus 2 _ _ fun _ =>
          leafMatches_two alphaLu betaBus
            (im5 (mNeg (mN 4)) (mAdd (mMul (mN 8) mE) (mN _)) mE mE mE mE)
            (im5 (mNeg (mN 4)) (mAdd (mMul (mN 8) mE) (mN _)) mE mE mE mE)))
      (arrayMatches_ofFn alphaLu betaBus 2 _ _ fun _ =>
        leafMatches_two alphaLu betaBus
          (im5 (mNeg (mN 4)) (mAdd (mMul (mN 8) mE) (mN _)) mE mE mE mE)
          (im5 (mNeg (mN 4)) (mAdd (mMul (mN 8) mE) (mN _)) mE mE mE mE)))
      (arrayMatches_singleton alphaLu betaBus (leafMatches_one alphaLu betaBus (im5 (mNeg m1) mE mE mE mE mE))))
      (arrayMatches_replicate_empty alphaLu betaBus 3))
    (by decide) (by simp only [List.append_nil, List.append_assoc])

def whirVerDMerkleBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let hLeft := w 2 0; let hRight := w 2 1; let hNode := w 2 2
  let dmM1 := w 2 3; let callId := w 2 4; let dmM2 := w 2 5
  let useL := (1 : Goldilocks) - dmM2; let useR := (1 : Goldilocks) - dmM1
  let h0Whir := digest64Words (blake2bDomainH0 5)
  let pLeft : List GlBusItem := (List.finRange 2).flatMap fun s =>
    let l0 := 2 * s.val; let l1 := 2 * s.val + 1
    [(useL, tagB2Out, [hLeft, Goldilocks.ofNat l0, w 0 ⟨l0, by omega⟩, w 0 ⟨8 + l0, by omega⟩, w 0 ⟨4 + l0, by omega⟩, w 0 ⟨12 + l0, by omega⟩]),
     (useL, tagB2Out, [hLeft, Goldilocks.ofNat l1, w 0 ⟨l1, by omega⟩, w 0 ⟨8 + l1, by omega⟩, w 0 ⟨4 + l1, by omega⟩, w 0 ⟨12 + l1, by omega⟩])]
  let pRight : List GlBusItem := (List.finRange 2).flatMap fun s =>
    let l0 := 2 * s.val; let l1 := 2 * s.val + 1
    [(useR, tagB2Out, [hRight, Goldilocks.ofNat l0, w 1 ⟨l0, by omega⟩, w 1 ⟨8 + l0, by omega⟩, w 1 ⟨4 + l0, by omega⟩, w 1 ⟨12 + l0, by omega⟩]),
     (useR, tagB2Out, [hRight, Goldilocks.ofNat l1, w 1 ⟨l1, by omega⟩, w 1 ⟨8 + l1, by omega⟩, w 1 ⟨4 + l1, by omega⟩, w 1 ⟨12 + l1, by omega⟩])]
  let t128 := Goldilocks.ofNat 128
  let pIn : List GlBusItem := (List.finRange 4).flatMap fun l =>
    let wW0 := h0Whir[l.val]!; let wW4 := h0Whir[4 + l.val]!
    [(-1, tagB2In, [hNode, Goldilocks.ofNat l.val, 0, Goldilocks.ofNat (wW0.toNat % 2 ^ 32), Goldilocks.ofNat (wW0.toNat / 2 ^ 32), t128, 1]),
     (-1, tagB2In, [hNode, Goldilocks.ofNat l.val, 1, Goldilocks.ofNat (wW4.toNat % 2 ^ 32), Goldilocks.ofNat (wW4.toNat / 2 ^ 32), t128, 1])]
  let neg4L := -(Goldilocks.ofNat 4) * useL
  let neg4R := -(Goldilocks.ofNat 4) * useR
  let pbase := Goldilocks.ofNat 8 * hNode
  let pMsgL : List GlBusItem := (List.finRange 2).flatMap fun s =>
    let p0 := 2 * s.val; let p1 := 2 * s.val + 1
    [(neg4L, tagU64Pack, [pbase + Goldilocks.ofNat p0, w 0 ⟨2 * p0, by omega⟩, w 0 ⟨8 + 2 * p0, by omega⟩, w 0 ⟨2 * p0 + 1, by omega⟩, w 0 ⟨8 + 2 * p0 + 1, by omega⟩]),
     (neg4L, tagU64Pack, [pbase + Goldilocks.ofNat p1, w 0 ⟨2 * p1, by omega⟩, w 0 ⟨8 + 2 * p1, by omega⟩, w 0 ⟨2 * p1 + 1, by omega⟩, w 0 ⟨8 + 2 * p1 + 1, by omega⟩])]
  let pMsgR : List GlBusItem := (List.finRange 2).flatMap fun s =>
    let p0 := 2 * s.val; let p1 := 2 * s.val + 1
    [(neg4R, tagU64Pack, [pbase + Goldilocks.ofNat (4 + p0), w 1 ⟨2 * p0, by omega⟩, w 1 ⟨8 + 2 * p0, by omega⟩, w 1 ⟨2 * p0 + 1, by omega⟩, w 1 ⟨8 + 2 * p0 + 1, by omega⟩]),
     (neg4R, tagU64Pack, [pbase + Goldilocks.ofNat (4 + p1), w 1 ⟨2 * p1, by omega⟩, w 1 ⟨8 + 2 * p1, by omega⟩, w 1 ⟨2 * p1 + 1, by omega⟩, w 1 ⟨8 + 2 * p1 + 1, by omega⟩])]
  pLeft ++ pRight ++ pIn ++ pMsgL ++ pMsgR ++
    [(-1, tagB2MerkleCall, [callId, hNode, hLeft, hRight, dmM1 + Goldilocks.ofNat 2 * dmM2])]

theorem whirVerDMerkleBusItems_bounds (w : MacroRow Goldilocks) :
    (whirVerDMerkleBusItems w).length ≤ 35 ∧ ∀ it ∈ whirVerDMerkleBusItems w, it.2.2.length ≤ 16 := by
  unfold whirVerDMerkleBusItems
  generalize digest64Words (blake2bDomainH0 5) = h0Whir
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | rfl <;> simp

theorem whirVerDMerkleLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (whirVerDMerkleLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (whirVerDMerkleBusItems w) := by
  unfold whirVerDMerkleLeaves whirVerDMerkleBusItems
  generalize digest64Words (blake2bDomainH0 5) = h0Whir
  have huL := mSub m1 (mE (b := w 2 5))
  have huR := mSub m1 (mE (b := w 2 3))
  have hn4L := mMul (mNeg (mN 4)) huL
  have hn4R := mMul (mNeg (mN 4)) huR
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus (arrayMatches_append alphaLu betaBus
        (arrayMatches_append alphaLu betaBus (arrayMatches_append alphaLu betaBus
          (arrayMatches_append alphaLu betaBus
            (arrayMatches_ofFn alphaLu betaBus 2 _ _ fun _ =>
              leafMatches_two alphaLu betaBus (im6 huL mE (mN _) mE mE mE mE) (im6 huL mE (mN _) mE mE mE mE))
            (arrayMatches_ofFn alphaLu betaBus 2 _ _ fun _ =>
              leafMatches_two alphaLu betaBus (im6 huR mE (mN _) mE mE mE mE) (im6 huR mE (mN _) mE mE mE mE)))
          (arrayMatches_ofFn alphaLu betaBus 4 _ _ fun _ =>
            leafMatches_two alphaLu betaBus
              (im7 (mNeg m1) mE (mN _) m0 (mN _) (mN _) (mN 128) m1)
              (im7 (mNeg m1) mE (mN _) m1 (mN _) (mN _) (mN 128) m1)))
        (arrayMatches_ofFn alphaLu betaBus 2 _ _ fun _ =>
          leafMatches_two alphaLu betaBus
            (im5 hn4L (mAdd (mMul (mN 8) mE) (mN _)) mE mE mE mE)
            (im5 hn4L (mAdd (mMul (mN 8) mE) (mN _)) mE mE mE mE)))
      (arrayMatches_ofFn alphaLu betaBus 2 _ _ fun _ =>
        leafMatches_two alphaLu betaBus
          (im5 hn4R (mAdd (mMul (mN 8) mE) (mN _)) mE mE mE mE)
          (im5 hn4R (mAdd (mMul (mN 8) mE) (mN _)) mE mE mE mE)))
      (arrayMatches_singleton alphaLu betaBus
        (leafMatches_one alphaLu betaBus (im5 (mNeg m1) mE mE mE mE (mAdd mE (mMul (mN 2) mE))))))
      (arrayMatches_replicate_empty alphaLu betaBus 3))
    (by decide) (by simp only [List.append_nil, List.append_assoc])

def dPackBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let xorIts : List GlBusItem := (List.finRange 8).flatMap fun s =>
    [(1, tagXor, [w 0 ⟨2 * s.val, by omega⟩, 0, w 0 ⟨2 * s.val, by omega⟩]),
     (1, tagXor, [w 0 ⟨2 * s.val + 1, by omega⟩, 0, w 0 ⟨2 * s.val + 1, by omega⟩])]
  let b0 : Fin 8 → Goldilocks := fun j => w 0 ⟨j.val, by omega⟩
  let b1 : Fin 8 → Goldilocks := fun j => w 0 ⟨8 + j.val, by omega⟩
  let packMult := -(Goldilocks.ofNat 4) * (w 2 0 + w 2 4)
  let c128 := Goldilocks.ofNat 128
  xorIts ++
    [(packMult, tagU64Pack, [w 2 5, lo32 b0, hi32 b0, lo32 b1, hi32 b1]),
     (w 2 3, tagXor, [w 1 5, c128, w 1 5 + c128]),
     (-1, tagPackCall, [w 1 7, w 1 6, w 1 8, w 1 9, w 2 6, w 2 7, w 1 10])]

theorem dPackBusItems_bounds (w : MacroRow Goldilocks) :
    (dPackBusItems w).length ≤ 35 ∧ ∀ it ∈ dPackBusItems w, it.2.2.length ≤ 11 := by
  unfold dPackBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl) <;> simp

theorem dPackLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (dPackLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (dPackBusItems w) := by
  unfold dPackLeaves dPackBusItems
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus
        (arrayMatches_ofFn alphaLu betaBus 8 _ _ fun _ =>
          leafMatches_two alphaLu betaBus (im3 m1 mE m0 mE) (im3 m1 mE m0 mE))
        (arrayMatches_replicate_empty alphaLu betaBus 4))
      (am_arr4
        (leafMatches_one alphaLu betaBus (im5 (mMul (mNeg (mN 4)) (mAdd mE mE)) mE
          (lo32_embed_toModel (fun j : Fin 8 => w 0 ⟨j.val, by omega⟩))
          (hi32_embed_toModel (fun j : Fin 8 => w 0 ⟨j.val, by omega⟩))
          (lo32_embed_toModel (fun j : Fin 8 => w 0 ⟨8 + j.val, by omega⟩))
          (hi32_embed_toModel (fun j : Fin 8 => w 0 ⟨8 + j.val, by omega⟩))))
        (leafMatches_one alphaLu betaBus (im3 mE mE (mN 128) (mAdd mE (mN 128))))
        (leafMatches_empty alphaLu betaBus)
        (leafMatches_one alphaLu betaBus (im7 (mNeg m1) mE mE mE mE mE mE mE))))
    (by decide) (by simp only [List.append_nil, List.cons_append, List.nil_append])

def dChainBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let tLo := w 2 0; let f0 := w 2 1; let hCur := w 2 2; let hPrev := w 2 3
  let isFirst := w 2 4; let hasStateMsg := w 2 5; let isRomBlk := w 2 6; let hasB2In := w 2 7
  let domId := w 2 8; let hState := w 2 9; let msgPairBase := w 2 10; let callId := w 2 11
  let romBlkIdx := w 2 12; let isRomFirst := w 2 14; let domOrHPrev := w 2 15
  let pIn : List GlBusItem := (List.finRange 4).flatMap fun l =>
    [(-hasB2In, tagB2In, [hCur, Goldilocks.ofNat l.val, 0, w 0 ⟨2 * l.val, by omega⟩, w 0 ⟨2 * l.val + 1, by omega⟩, tLo, f0]),
     (-hasB2In, tagB2In, [hCur, Goldilocks.ofNat l.val, 1, w 0 ⟨2 * (4 + l.val), by omega⟩, w 0 ⟨2 * (4 + l.val) + 1, by omega⟩, tLo, f0])]
  let hasPrevOut := hasB2In - isFirst
  let pPrev : List GlBusItem := (List.finRange 2).flatMap fun s =>
    let l0 := 2 * s.val; let l1 := 2 * s.val + 1
    [(hasPrevOut, tagB2Out, [hPrev, Goldilocks.ofNat l0, w 0 ⟨2 * l0, by omega⟩, w 0 ⟨2 * l0 + 1, by omega⟩, w 0 ⟨2 * (4 + l0), by omega⟩, w 0 ⟨2 * (4 + l0) + 1, by omega⟩]),
     (hasPrevOut, tagB2Out, [hPrev, Goldilocks.ofNat l1, w 0 ⟨2 * l1, by omega⟩, w 0 ⟨2 * l1 + 1, by omega⟩, w 0 ⟨2 * (4 + l1), by omega⟩, w 0 ⟨2 * (4 + l1) + 1, by omega⟩])]
  let mid : List GlBusItem :=
    [(isFirst, tagV7Circ, [0, domId, w 0 12, w 0 13, w 0 14, w 0 15]),
     (-isRomBlk, tagRomHashChain, [hCur, romBlkIdx, f0]),
     (isRomBlk - isRomFirst, tagRomHashChain, [hPrev, romBlkIdx - 1, 0])]
  let pStOut : List GlBusItem := (List.finRange 2).flatMap fun s =>
    let l0 := 2 * s.val; let l1 := 2 * s.val + 1
    [(hasStateMsg, tagB2Out, [hState, Goldilocks.ofNat l0, w 1 ⟨2 * l0, by omega⟩, w 1 ⟨2 * l0 + 1, by omega⟩, w 1 ⟨2 * (4 + l0), by omega⟩, w 1 ⟨2 * (4 + l0) + 1, by omega⟩]),
     (hasStateMsg, tagB2Out, [hState, Goldilocks.ofNat l1, w 1 ⟨2 * l1, by omega⟩, w 1 ⟨2 * l1 + 1, by omega⟩, w 1 ⟨2 * (4 + l1), by omega⟩, w 1 ⟨2 * (4 + l1) + 1, by omega⟩])]
  let stMult := -(Goldilocks.ofNat 4) * hasStateMsg
  let pStPack : List GlBusItem := (List.finRange 4).flatMap fun p =>
    [(stMult, tagU64Pack, [msgPairBase + Goldilocks.ofNat p.val, w 1 ⟨4 * p.val, by omega⟩, w 1 ⟨4 * p.val + 1, by omega⟩, w 1 ⟨4 * p.val + 2, by omega⟩, w 1 ⟨4 * p.val + 3, by omega⟩])]
  let tail : List GlBusItem :=
    [(-(hasB2In - isRomBlk), tagB2Call, [callId, hCur, tLo, f0, isFirst, domOrHPrev]),
     (-hasStateMsg, tagPackCall, [callId, Goldilocks.ofNat 5, msgPairBase, hState, 0, 0, 0]),
     (-(Goldilocks.ofNat 8) * isRomBlk, tagRomBlkAuth, [hCur, romBlkIdx])]
  pIn ++ pPrev ++ mid ++ pStOut ++ pStPack ++ tail

theorem dChainBusItems_bounds (w : MacroRow Goldilocks) :
    (dChainBusItems w).length ≤ 35 ∧ ∀ it ∈ dChainBusItems w, it.2.2.length ≤ 11 := by
  unfold dChainBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl) <;> simp

theorem dChainLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (dChainLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (dChainBusItems w) := by
  unfold dChainLeaves dChainBusItems
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus (arrayMatches_append alphaLu betaBus
        (arrayMatches_append alphaLu betaBus (arrayMatches_append alphaLu betaBus
          (arrayMatches_ofFn alphaLu betaBus 4 _ _ fun _ =>
            leafMatches_two alphaLu betaBus (im7 (mNeg mE) mE (mN _) m0 mE mE mE mE) (im7 (mNeg mE) mE (mN _) m1 mE mE mE mE))
          (arrayMatches_ofFn alphaLu betaBus 2 _ _ fun _ =>
            leafMatches_two alphaLu betaBus (im6 (mSub mE mE) mE (mN _) mE mE mE mE) (im6 (mSub mE mE) mE (mN _) mE mE mE mE)))
        (am_arr2
          (leafMatches_one alphaLu betaBus (im6 mE m0 mE mE mE mE mE))
          (leafMatches_two alphaLu betaBus (im3 (mNeg mE) mE mE mE) (im3 (mSub mE mE) mE (mSub mE m1) m0))))
      (arrayMatches_ofFn alphaLu betaBus 2 _ _ fun _ =>
        leafMatches_two alphaLu betaBus (im6 mE mE (mN _) mE mE mE mE) (im6 mE mE (mN _) mE mE mE mE)))
      (arrayMatches_ofFn alphaLu betaBus 4 _ _ fun _ =>
        leafMatches_one alphaLu betaBus (im5 (mMul (mNeg (mN 4)) mE) (mAdd mE (mN _)) mE mE mE mE)))
      (am_arr2
        (leafMatches_two alphaLu betaBus
          (im6 (mNeg (mSub mE mE)) mE mE mE mE mE mE)
          (im7 (mNeg mE) mE (mN 5) mE mE m0 m0 m0))
        (leafMatches_one alphaLu betaBus (im2 (mMul (mNeg (mN 8)) mE) mE mE))))
    (by decide) (by simp only [List.cons_append, List.nil_append, List.append_assoc])

def dPubBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let romBase := Goldilocks.ofNat romIoBaseFixed
  let hLast := w 2 1; let blkLast := w 2 2
  let pPub : List GlBusItem := (List.finRange 2).flatMap fun s =>
    let k0 := 2 * s.val; let k1 := 2 * s.val + 1
    [(1, tagPubIo, [romBase + Goldilocks.ofNat k0, w 0 ⟨4 * k0, by omega⟩, w 0 ⟨4 * k0 + 1, by omega⟩, w 0 ⟨4 * k0 + 2, by omega⟩, w 0 ⟨4 * k0 + 3, by omega⟩]),
     (1, tagPubIo, [romBase + Goldilocks.ofNat k1, w 0 ⟨4 * k1, by omega⟩, w 0 ⟨4 * k1 + 1, by omega⟩, w 0 ⟨4 * k1 + 2, by omega⟩, w 0 ⟨4 * k1 + 3, by omega⟩])]
  let pOut : List GlBusItem := (List.finRange 2).flatMap fun s =>
    let l0 := 2 * s.val; let l1 := 2 * s.val + 1
    [(1, tagB2Out, [hLast, Goldilocks.ofNat l0, w 0 ⟨2 * l0, by omega⟩, w 0 ⟨2 * l0 + 1, by omega⟩, w 0 ⟨2 * (4 + l0), by omega⟩, w 0 ⟨2 * (4 + l0) + 1, by omega⟩]),
     (1, tagB2Out, [hLast, Goldilocks.ofNat l1, w 0 ⟨2 * l1, by omega⟩, w 0 ⟨2 * l1 + 1, by omega⟩, w 0 ⟨2 * (4 + l1), by omega⟩, w 0 ⟨2 * (4 + l1) + 1, by omega⟩])]
  pPub ++ pOut ++
    [(1, tagPubIo, [romBase + Goldilocks.ofNat 4, blkLast, 0, 0, 0]),
     (1, tagRomHashChain, [hLast, blkLast, 1])]

theorem dPubBusItems_bounds (w : MacroRow Goldilocks) :
    (dPubBusItems w).length ≤ 35 ∧ ∀ it ∈ dPubBusItems w, it.2.2.length ≤ 11 := by
  unfold dPubBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl) <;> simp

theorem dPubLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (dPubLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (dPubBusItems w) := by
  unfold dPubLeaves dPubBusItems
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus
        (arrayMatches_append alphaLu betaBus
          (arrayMatches_ofFn alphaLu betaBus 2 _ _ fun _ =>
            leafMatches_two alphaLu betaBus
              (im5 m1 (mAdd (mN romIoBaseFixed) (mN _)) mE mE mE mE)
              (im5 m1 (mAdd (mN romIoBaseFixed) (mN _)) mE mE mE mE))
          (arrayMatches_ofFn alphaLu betaBus 2 _ _ fun _ =>
            leafMatches_two alphaLu betaBus (im6 m1 mE (mN _) mE mE mE mE) (im6 m1 mE (mN _) mE mE mE mE)))
        (arrayMatches_singleton alphaLu betaBus
          (leafMatches_two alphaLu betaBus (im5 m1 (mAdd (mN romIoBaseFixed) (mN 4)) mE m0 m0 m0) (im3 m1 mE mE m1))))
      (arrayMatches_replicate_empty alphaLu betaBus 11))
    (by decide) (by simp only [List.append_nil, List.append_assoc])

/-! ### `WhirVerAir` FSM & `s_DagAuth` Sub-Modes (`s_FsmMathA`, `s_FsmMathB`, `s_FsmMerkle`, `s_FsmCh`, `s_DagAuth`) -/

def fsmHeaderBusItems (w : MacroRow Goldilocks) (eNext yNext : Fin 5 → Goldilocks) : List GlBusItem :=
  [(-1, tagFsmExec, [w 1 0, w 1 1, w 1 3, w 1 4, w 1 5, w 1 6,
     w 2 0, w 2 1, w 2 2, w 2 3, w 2 4, w 2 5, w 2 6, w 2 7, w 2 8, w 2 9]),
   (1, tagFsmExec, [w 1 7, w 1 8, w 1 10, w 1 11, w 1 12, w 1 13,
     eNext 0, eNext 1, eNext 2, eNext 3, eNext 4,
     yNext 0, yNext 1, yNext 2, yNext 3, yNext 4]),
   (1, tagPhaseCfg, [w 1 1, w 1 17, w 1 18, w 1 19, w 3 0, w 3 1]),
   (1, tagXor, [w 1 14, 0, w 1 14]),
   (1, tagXor, [w 1 15, 0, w 1 15]),
   (1, tagXor, [w 1 16, 0, w 1 16])]

private theorem fsmHeaderLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks)
    {eNE yNE : Fin 5 → GoldilocksExt5} {eNG yNG : Fin 5 → Goldilocks}
    (heN : ∀ k, (eNE k).toModel = glM (eNG k)) (hyN : ∀ k, (yNE k).toModel = glM (yNG k)) :
    ArrayMatchesBus alphaLu betaBus
      (fsmHeaderLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w) eNE yNE)
      4 (fsmHeaderBusItems w eNG yNG) := by
  unfold fsmHeaderLeaves fsmHeaderBusItems
  exact am_arr4
    (leafMatches_one alphaLu betaBus (im16 (mNeg m1) mE mE mE mE mE mE mE mE mE mE mE mE mE mE mE mE))
    (leafMatches_one alphaLu betaBus
      (im16 m1 mE mE mE mE mE mE (heN 0) (heN 1) (heN 2) (heN 3) (heN 4) (hyN 0) (hyN 1) (hyN 2) (hyN 3) (hyN 4)))
    (leafMatches_two alphaLu betaBus (im6 m1 mE mE mE mE mE mE) (im3 m1 mE m0 mE))
    (leafMatches_two alphaLu betaBus (im3 m1 mE m0 mE) (im3 m1 mE m0 mE))

def fsmMathABusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let maWrY := w 2 15; let maWrMem := w 2 16 + w 2 19; let maLoadA0 := w 2 17; let maRegLin := w 1 2
  let memEn := (1 : Goldilocks) - maRegLin
  let keepE := maWrY + maLoadA0 + w 2 19 + maRegLin
  let en : Fin 5 → Goldilocks := fun k => (1 - keepE) * w 0 ⟨15 + k.val, by omega⟩ + keepE * w 2 ⟨k.val, by omega⟩
  let yn : Fin 5 → Goldilocks := fun k => maWrY * w 0 ⟨15 + k.val, by omega⟩ + (1 - maWrY) * w 2 ⟨5 + k.val, by omega⟩
  let addr := w 1 18 + w 1 19 * w 1 5
  let mnew (k : Fin 5) := maWrMem * w 0 ⟨15 + k.val, by omega⟩ + (1 - maWrMem) * w 0 ⟨5 + k.val, by omega⟩
  fsmHeaderBusItems w en yn ++
    [(-memEn, tagMem, [addr, w 2 10, w 0 5, w 0 6, w 0 7, w 0 8, w 0 9]),
     (memEn, tagMem, [addr, w 1 0 + 1, mnew 0, mnew 1, mnew 2, mnew 3, mnew 4]),
     (memEn, tagXor, [w 2 11, 0, w 2 11]),
     (memEn, tagXor, [w 2 12, 0, w 2 12]),
     (memEn, tagXor, [w 2 13, 0, w 2 13])]

theorem fsmMathABusItems_bounds (w : MacroRow Goldilocks) :
    (fsmMathABusItems w).length ≤ 35 ∧ ∀ it ∈ fsmMathABusItems w, it.2.2.length ≤ 16 := by
  unfold fsmMathABusItems fsmHeaderBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl) <;> simp

theorem fsmMathALeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (fsmMathALeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (fsmMathABusItems w) := by
  unfold fsmMathALeaves fsmMathABusItems
  have hWrM := mAdd (mE (b := w 2 16)) (mE (b := w 2 19))
  have hEn := mSub m1 (mE (b := w 1 2))
  have hKE := mAdd (mAdd (mAdd (mE (b := w 2 15)) (mE (b := w 2 17))) (mE (b := w 2 19))) (mE (b := w 1 2))
  have hAddr := mAdd (mE (b := w 1 18)) (mMul (mE (b := w 1 19)) (mE (b := w 1 5)))
  have hmnew : ∀ k : Fin 5,
      ((((mapMacroRow GoldilocksExt5.embed w 2 16).add (mapMacroRow GoldilocksExt5.embed w 2 19)).mul
          (mapMacroRow GoldilocksExt5.embed w 0 ⟨15 + k.val, by omega⟩)).add
        ((GoldilocksExt5.one.sub ((mapMacroRow GoldilocksExt5.embed w 2 16).add (mapMacroRow GoldilocksExt5.embed w 2 19))).mul
          (mapMacroRow GoldilocksExt5.embed w 0 ⟨5 + k.val, by omega⟩))).toModel =
      glM ((w 2 16 + w 2 19) * w 0 ⟨15 + k.val, by omega⟩ +
        (1 - (w 2 16 + w 2 19)) * w 0 ⟨5 + k.val, by omega⟩) :=
    fun _ => mAdd (mMul hWrM mE) (mMul (mSub m1 hWrM) mE)
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus
        (fsmHeaderLeaves_matches alphaLu betaBus w
          (fun _ => mAdd (mMul (mSub m1 hKE) mE) (mMul hKE mE))
          (fun _ => mAdd (mMul mE mE) (mMul (mSub m1 mE) mE)))
        (am_arr4
          (leafMatches_one alphaLu betaBus (im7 (mNeg hEn) hAddr mE mE mE mE mE mE))
          (leafMatches_one alphaLu betaBus (im7 hEn hAddr (mAdd mE m1)
            (hmnew 0) (hmnew 1) (hmnew 2) (hmnew 3) (hmnew 4)))
          (leafMatches_two alphaLu betaBus (im3 hEn mE m0 mE) (im3 hEn mE m0 mE))
          (leafMatches_one alphaLu betaBus (im3 hEn mE m0 mE))))
      (arrayMatches_replicate_empty alphaLu betaBus 8))
    (by decide) (by simp only [List.append_nil, List.cons_append, List.nil_append])

def fsmMathBBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let isHorner := w 2 14 + w 2 15; let isFold := w 2 16; let isPw := w 2 17; let isYSq := w 2 18
  let isBrEq := w 1 2 + w 1 9
  let memEn := isHorner + isFold + isPw
  let keepE := isYSq + isBrEq
  let en : Fin 5 → Goldilocks := fun k => (1 - keepE) * w 0 ⟨15 + k.val, by omega⟩ + keepE * w 2 ⟨k.val, by omega⟩
  let yn : Fin 5 → Goldilocks := fun k => isYSq * w 0 ⟨15 + k.val, by omega⟩ + (1 - isYSq) * w 2 ⟨5 + k.val, by omega⟩
  let addr := w 1 18 + (isHorner + isPw) * w 1 4 + isFold * w 1 5
  let mold (k : Fin 5) :=
    isHorner * w 0 ⟨10 + k.val, by omega⟩ + isFold * (w 0 ⟨k.val, by omega⟩ + w 2 ⟨k.val, by omega⟩) +
    isPw * w 0 ⟨k.val, by omega⟩
  fsmHeaderBusItems w en yn ++
    [(-memEn, tagMem, [addr, w 2 10, mold 0, mold 1, mold 2, mold 3, mold 4]),
     (memEn, tagMem, [addr, w 1 0 + 1, mold 0, mold 1, mold 2, mold 3, mold 4]),
     (memEn, tagXor, [w 2 11, 0, w 2 11]),
     (memEn, tagXor, [w 2 12, 0, w 2 12]),
     (memEn, tagXor, [w 2 13, 0, w 2 13])]

theorem fsmMathBBusItems_bounds (w : MacroRow Goldilocks) :
    (fsmMathBBusItems w).length ≤ 35 ∧ ∀ it ∈ fsmMathBBusItems w, it.2.2.length ≤ 16 := by
  unfold fsmMathBBusItems fsmHeaderBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl) <;> simp

theorem fsmMathBLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (fsmMathBLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (fsmMathBBusItems w) := by
  unfold fsmMathBLeaves fsmMathBBusItems
  have hH := mAdd (mE (b := w 2 14)) (mE (b := w 2 15))
  have hEn := mAdd (mAdd hH (mE (b := w 2 16))) (mE (b := w 2 17))
  have hKE := mAdd (mE (b := w 2 18)) (mAdd (mE (b := w 1 2)) (mE (b := w 1 9)))
  have hAddr := mAdd (mAdd (mE (b := w 1 18)) (mMul (mAdd hH (mE (b := w 2 17))) (mE (b := w 1 4))))
    (mMul (mE (b := w 2 16)) (mE (b := w 1 5)))
  have hmold : ∀ k : Fin 5,
      (((((mapMacroRow GoldilocksExt5.embed w 2 14).add (mapMacroRow GoldilocksExt5.embed w 2 15)).mul
          (mapMacroRow GoldilocksExt5.embed w 0 ⟨10 + k.val, by omega⟩)).add
        ((mapMacroRow GoldilocksExt5.embed w 2 16).mul
          ((mapMacroRow GoldilocksExt5.embed w 0 ⟨k.val, by omega⟩).add
            (mapMacroRow GoldilocksExt5.embed w 2 ⟨k.val, by omega⟩)))).add
        ((mapMacroRow GoldilocksExt5.embed w 2 17).mul
          (mapMacroRow GoldilocksExt5.embed w 0 ⟨k.val, by omega⟩))).toModel =
      glM ((w 2 14 + w 2 15) * w 0 ⟨10 + k.val, by omega⟩ +
        w 2 16 * (w 0 ⟨k.val, by omega⟩ + w 2 ⟨k.val, by omega⟩) +
        w 2 17 * w 0 ⟨k.val, by omega⟩) :=
    fun _ => mAdd (mAdd (mMul hH mE) (mMul mE (mAdd mE mE))) (mMul mE mE)
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus
        (fsmHeaderLeaves_matches alphaLu betaBus w
          (fun _ => mAdd (mMul (mSub m1 hKE) mE) (mMul hKE mE))
          (fun _ => mAdd (mMul mE mE) (mMul (mSub m1 mE) mE)))
        (am_arr4
          (leafMatches_one alphaLu betaBus (im7 (mNeg hEn) hAddr mE
            (hmold 0) (hmold 1) (hmold 2) (hmold 3) (hmold 4)))
          (leafMatches_one alphaLu betaBus (im7 hEn hAddr (mAdd mE m1)
            (hmold 0) (hmold 1) (hmold 2) (hmold 3) (hmold 4)))
          (leafMatches_two alphaLu betaBus (im3 hEn mE m0 mE) (im3 hEn mE m0 mE))
          (leafMatches_one alphaLu betaBus (im3 hEn mE m0 mE))))
      (arrayMatches_replicate_empty alphaLu betaBus 8))
    (by decide) (by simp only [List.append_nil, List.cons_append, List.nil_append])

def fsmMerkleBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let mkR0e := w 2 14; let mkR0o := w 2 15; let mkAe0 := w 2 16; let mkMul := w 2 17
  let mkInv := w 2 18; let mkHalt := w 1 2; let mkRet := w 1 9; let aux := w 2 19
  let isR0 := mkR0e + mkR0o; let memEn := isR0 + mkMul + mkInv
  let keepEBase := mkR0e + mkR0o + mkAe0 + mkRet
  let en : Fin 5 → Goldilocks := fun k =>
    let addOne : Goldilocks := if k.val == 0 then mkR0o else 0
    keepEBase * w 2 ⟨k.val, by omega⟩ + addOne + mkMul * w 0 ⟨15 + k.val, by omega⟩ + mkInv * w 0 ⟨k.val, by omega⟩
  let yn : Fin 5 → Goldilocks := fun k => (1 - mkHalt) * w 2 ⟨5 + k.val, by omega⟩
  let addr := w 1 18 + w 1 19 * w 1 5
  let mold (k : Fin 5) := isR0 * w 0 ⟨10 + k.val, by omega⟩ + (mkMul + mkInv) * w 0 ⟨5 + k.val, by omega⟩
  let mnew (k : Fin 5) := isR0 * w 0 ⟨15 + k.val, by omega⟩ + (mkMul + mkInv) * w 0 ⟨5 + k.val, by omega⟩
  fsmHeaderBusItems w en yn ++
    [(-memEn, tagMem, [addr, w 2 10, mold 0, mold 1, mold 2, mold 3, mold 4]),
     (memEn, tagMem, [addr, w 1 0 + 1, mnew 0, mnew 1, mnew 2, mnew 3, mnew 4]),
     (memEn, tagXor, [w 2 11, 0, w 2 11]),
     (memEn, tagXor, [w 2 12, 0, w 2 12]),
     (memEn, tagXor, [w 2 13, 0, w 2 13]),
     (mkR0o, tagPackCall, [Goldilocks.ofNat 4 * w 1 0, 0, w 1 6, aux, w 2 0, 0, 0])]

theorem fsmMerkleBusItems_bounds (w : MacroRow Goldilocks) :
    (fsmMerkleBusItems w).length ≤ 35 ∧ ∀ it ∈ fsmMerkleBusItems w, it.2.2.length ≤ 16 := by
  unfold fsmMerkleBusItems fsmHeaderBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

theorem fsmMerkleLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (fsmMerkleLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (fsmMerkleBusItems w) := by
  unfold fsmMerkleLeaves fsmMerkleBusItems
  have hR0 := mAdd (mE (b := w 2 14)) (mE (b := w 2 15))
  have hEn := mAdd (mAdd hR0 (mE (b := w 2 17))) (mE (b := w 2 18))
  have hKB := mAdd (mAdd hR0 (mE (b := w 2 16))) (mE (b := w 1 9))
  have hAddr := mAdd (mE (b := w 1 18)) (mMul (mE (b := w 1 19)) (mE (b := w 1 5)))
  have hMI := mAdd (mE (b := w 2 17)) (mE (b := w 2 18))
  let enG : Fin 5 → Goldilocks := fun k =>
    (w 2 14 + w 2 15 + w 2 16 + w 1 9) * w 2 ⟨k.val, by omega⟩ +
    (if k.val == 0 then w 2 15 else 0) +
    w 2 17 * w 0 ⟨15 + k.val, by omega⟩ + w 2 18 * w 0 ⟨k.val, by omega⟩
  let ynG : Fin 5 → Goldilocks := fun k => (1 - w 1 2) * w 2 ⟨5 + k.val, by omega⟩
  have hmold : ∀ k : Fin 5,
      ((((mapMacroRow GoldilocksExt5.embed w 2 14).add (mapMacroRow GoldilocksExt5.embed w 2 15)).mul
          (mapMacroRow GoldilocksExt5.embed w 0 ⟨10 + k.val, by omega⟩)).add
        (((mapMacroRow GoldilocksExt5.embed w 2 17).add (mapMacroRow GoldilocksExt5.embed w 2 18)).mul
          (mapMacroRow GoldilocksExt5.embed w 0 ⟨5 + k.val, by omega⟩))).toModel =
      glM ((w 2 14 + w 2 15) * w 0 ⟨10 + k.val, by omega⟩ +
        (w 2 17 + w 2 18) * w 0 ⟨5 + k.val, by omega⟩) :=
    fun _ => mAdd (mMul hR0 mE) (mMul hMI mE)
  have hmnew : ∀ k : Fin 5,
      ((((mapMacroRow GoldilocksExt5.embed w 2 14).add (mapMacroRow GoldilocksExt5.embed w 2 15)).mul
          (mapMacroRow GoldilocksExt5.embed w 0 ⟨15 + k.val, by omega⟩)).add
        (((mapMacroRow GoldilocksExt5.embed w 2 17).add (mapMacroRow GoldilocksExt5.embed w 2 18)).mul
          (mapMacroRow GoldilocksExt5.embed w 0 ⟨5 + k.val, by omega⟩))).toModel =
      glM ((w 2 14 + w 2 15) * w 0 ⟨15 + k.val, by omega⟩ +
        (w 2 17 + w 2 18) * w 0 ⟨5 + k.val, by omega⟩) :=
    fun _ => mAdd (mMul hR0 mE) (mMul hMI mE)
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus
        (fsmHeaderLeaves_matches alphaLu betaBus w (eNG := enG) (yNG := ynG)
          (fun k => by
            fin_cases k
            · dsimp only [enG]; exact mAdd (mAdd (mAdd (mMul hKB mE) mE) (mMul mE mE)) (mMul mE mE)
            · dsimp only [enG]; exact mAdd (mAdd (mAdd (mMul hKB mE) m0) (mMul mE mE)) (mMul mE mE)
            · dsimp only [enG]; exact mAdd (mAdd (mAdd (mMul hKB mE) m0) (mMul mE mE)) (mMul mE mE)
            · dsimp only [enG]; exact mAdd (mAdd (mAdd (mMul hKB mE) m0) (mMul mE mE)) (mMul mE mE)
            · dsimp only [enG]; exact mAdd (mAdd (mAdd (mMul hKB mE) m0) (mMul mE mE)) (mMul mE mE))
          (fun _ => mMul (mSub m1 mE) mE))
        (am_arr5
          (leafMatches_one alphaLu betaBus (im7 (mNeg hEn) hAddr mE
            (hmold 0) (hmold 1) (hmold 2) (hmold 3) (hmold 4)))
          (leafMatches_one alphaLu betaBus (im7 hEn hAddr (mAdd mE m1)
            (hmnew 0) (hmnew 1) (hmnew 2) (hmnew 3) (hmnew 4)))
          (leafMatches_two alphaLu betaBus (im3 hEn mE m0 mE) (im3 hEn mE m0 mE))
          (leafMatches_one alphaLu betaBus (im3 hEn mE m0 mE))
          (leafMatches_one alphaLu betaBus (im7 mE (mMul (mN 4) mE) m0 mE mE mE m0 m0))))
      (arrayMatches_replicate_empty alphaLu betaBus 7))
    (by decide) (by simp only [List.append_nil, List.cons_append, List.nil_append]; rfl)

def fsmChBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let oh := fsmChOh w
  let eB04 := oh ⟨0, by decide⟩ + oh ⟨3, by decide⟩
  let eMrg := oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩
  let eMrk := oh ⟨10, by decide⟩
  let ePop := oh ⟨12, by decide⟩
  let eRot := oh ⟨13, by decide⟩
  let eSet0 := oh ⟨18, by decide⟩
  let eKeep := (1 : Goldilocks) - eB04 - eMrg - eMrk - ePop - eRot - eSet0
  let en : Fin 5 → Goldilocks := fun k =>
    match k.val with
    | 0 => eKeep * w 2 0 + (eB04 + ePop) * w 0 0 + eMrg + eMrk * w 0 1 + eRot * w 2 1 + eSet0 * w 1 5
    | 1 => eKeep * w 2 1 + (eB04 + ePop) * w 0 1 + eMrg * w 2 5 + eMrk * (w 0 2 + 1) + eRot * w 2 2
    | 2 => eKeep * w 2 2 + (eB04 + ePop) * w 0 2 + oh ⟨7, by decide⟩ * w 2 2 + oh ⟨9, by decide⟩ * w 2 1 + eMrk * w 0 3 + eRot * w 2 3
    | 3 => eKeep * w 2 3 + (eB04 + ePop) * w 0 3 + oh ⟨7, by decide⟩ * w 2 3 + (oh ⟨9, by decide⟩ * (w 2 2 - w 1 19)) * inv2Base + eMrk * w 0 4 + eRot * w 2 4
    | _ => eKeep * w 2 4 + ePop * w 0 4 + eRot * w 1 5
  let yn : Fin 5 → Goldilocks := fun k =>
    if k.val == 0 then w 2 5 + Goldilocks.ofNat 26 * eMrg else w 2 ⟨5 + k.val, by omega⟩
  let chMemEn := oh ⟨2, by decide⟩ + eMrk
  let addr := w 1 18 + w 0 5 + Goldilocks.ofNat 256 * w 0 6
  let fourStep := Goldilocks.ofNat 4 * w 1 0
  let p0PlusJ := w 1 18 + w 1 4
  let isSib := oh ⟨8, by decide⟩ + oh ⟨9, by decide⟩
  let pbSib := Goldilocks.ofNat 8 * w 2 5 + w 1 18 + Goldilocks.ofNat 2 * oh ⟨9, by decide⟩
  fsmHeaderBusItems w en yn ++
    [(-chMemEn, tagMem, [addr, w 2 10, w 0 0, w 0 1, w 0 2, w 0 3, w 0 4]),
     (chMemEn, tagMem, [addr, w 1 0 + 1, oh ⟨2, by decide⟩ * (w 1 5 + w 3 0),
       eMrk * w 0 1, eMrk * w 0 2, eMrk * w 0 3, eMrk * w 0 4]),
     (chMemEn, tagXor, [w 2 11, 0, w 2 11]),
     (chMemEn, tagXor, [w 2 12, 0, w 2 12]),
     (chMemEn, tagXor, [w 2 13, 0, w 2 13]),
     (eMrk, tagXor, [w 0 5, 0, w 0 5]),
     (oh ⟨0, by decide⟩, tagPubIo, [p0PlusJ, w 0 0, w 0 1, w 0 2, w 0 3]),
     (oh ⟨3, by decide⟩, tagB2Out, [w 1 5, w 1 4, w 0 0, w 0 1, w 0 2, w 0 3]),
     (oh ⟨1, by decide⟩, tagB2Call, [fourStep, w 1 5, w 1 18 + w 1 6, w 1 19, w 3 0, w 2 0]),
     (oh ⟨7, by decide⟩, tagB2MerkleCall, [fourStep, w 2 5, w 2 0, w 2 1, 0]),
     (oh ⟨4, by decide⟩, tagPackCall, [fourStep, 0, w 1 6, w 2 0, w 1 5, 0, 0]),
     (oh ⟨5, by decide⟩, tagPackCall, [fourStep, Goldilocks.ofNat 4, w 2 0, w 2 1, w 2 2, w 2 3, w 1 5]),
     (oh ⟨6, by decide⟩, tagPackCall, [fourStep, w 1 18, w 1 5, 0, w 1 12, w 1 13, 0]),
     (isSib, tagPackCall, [fourStep, Goldilocks.ofNat 4, w 0 0, w 0 1, w 0 2, w 0 3, pbSib]),
     (isSib, tagPackCall, [fourStep + 1, Goldilocks.ofNat 4, w 0 4, w 0 5, w 0 6, w 0 7, pbSib + 1]),
     (oh ⟨9, by decide⟩, tagB2MerkleCall, [fourStep + Goldilocks.ofNat 2, w 2 5, w 2 0, w 2 0, 1 + w 1 19]),
     (-(oh ⟨11, by decide⟩ * w 3 0), tagExt5Bus, [p0PlusJ, w 2 0, w 2 1, w 2 2, w 2 3, w 2 4]),
     (oh ⟨12, by decide⟩, tagExt5Bus, [p0PlusJ, w 0 0, w 0 1, w 0 2, w 0 3, w 0 4]),
     (eMrk, tagXor, [w 0 6, Goldilocks.ofNat 240, w 0 6 + Goldilocks.ofNat 240])]

theorem fsmChBusItems_bounds (w : MacroRow Goldilocks) :
    (fsmChBusItems w).length ≤ 35 ∧ ∀ it ∈ fsmChBusItems w, it.2.2.length ≤ 16 := by
  unfold fsmChBusItems fsmHeaderBusItems
  generalize fsmChOh w = oh
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

theorem fsmChLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (fsmChLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (fsmChBusItems w) := by
  have hoh : ∀ k : Fin 20, (fsmChOh (mapMacroRow GoldilocksExt5.embed w) k).toModel = glM (fsmChOh w k) :=
    fsmChOh_embed_toModel w
  unfold fsmChLeaves fsmChBusItems
  generalize fsmChOh (mapMacroRow GoldilocksExt5.embed w) = ohE at hoh ⊢
  generalize fsmChOh w = ohG at hoh ⊢
  have hMrk := hoh ⟨10, by decide⟩
  have hPop := hoh ⟨12, by decide⟩
  have hMemEn := mAdd (hoh ⟨2, by decide⟩) hMrk
  have hAddr := mAdd (mAdd (mE (b := w 1 18)) (mE (b := w 0 5))) (mMul (mN 256) (mE (b := w 0 6)))
  have hFour := mMul (mN 4) (mE (b := w 1 0))
  have hP0J := mAdd (mE (b := w 1 18)) (mE (b := w 1 4))
  have hIsSib := mAdd (hoh ⟨8, by decide⟩) (hoh ⟨9, by decide⟩)
  have hPbSib := mAdd (mAdd (mMul (mN 8) (mE (b := w 2 5))) (mE (b := w 1 18))) (mMul (mN 2) (hoh ⟨9, by decide⟩))
  refine arrayMatches_congr_len alphaLu betaBus (by decide : 4 + 12 = 16) ?_
  refine arrayMatches_append alphaLu betaBus ?_ ?_
  · refine fsmHeaderLeaves_matches alphaLu betaBus w (fun k => ?_) (fun k => ?_)
    · rcases k with ⟨k, hk⟩
      match k with
      | 0 | 1 | 2 | 3 | 4 =>
        simp only [mapMacroRow, ext5_toModel_add, ext5_toModel_sub, ext5_toModel_mul,
          ext5_toModel_embed_gl, ext5_toModel_one, ext5_toModel_inv2_gl, hoh,
          glM_add, glM_sub, glM_mul, glM_one']
      | _ + 5 => omega
    · rcases k with ⟨k, hk⟩
      match k with
      | 0 =>
        simp only [beq_self_eq_true, ↓reduceIte, mapMacroRow, ext5_toModel_add, ext5_toModel_mul,
          ext5_toModel_embed_gl, ext5_toModel_ext5OfNat_gl, hoh, glM_add, glM_mul]
      | 1 | 2 | 3 | 4 =>
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, mapMacroRow, ext5_toModel_embed_gl]
      | _ + 5 => omega
  · exact arrayMatches_eq alphaLu betaBus
      (am_arr12
        (leafMatches_one alphaLu betaBus (im7 (mNeg hMemEn) hAddr mE mE mE mE mE mE))
        (leafMatches_one alphaLu betaBus (im7 hMemEn hAddr (mAdd mE m1)
          (mMul (hoh ⟨2, by decide⟩) (mAdd mE mE)) (mMul hMrk mE) (mMul hMrk mE) (mMul hMrk mE) (mMul hMrk mE)))
        (leafMatches_two alphaLu betaBus (im3 hMemEn mE m0 mE) (im3 hMemEn mE m0 mE))
        (leafMatches_two alphaLu betaBus (im3 hMemEn mE m0 mE) (im3 hMrk mE m0 mE))
        (leafMatches_two alphaLu betaBus
          (im5 (hoh ⟨0, by decide⟩) hP0J mE mE mE mE)
          (im6 (hoh ⟨3, by decide⟩) mE mE mE mE mE mE))
        (leafMatches_two alphaLu betaBus
          (im6 (hoh ⟨1, by decide⟩) hFour mE (mAdd mE mE) mE mE mE)
          (im5 (hoh ⟨7, by decide⟩) hFour mE mE mE m0))
        (leafMatches_one alphaLu betaBus (im7 (hoh ⟨4, by decide⟩) hFour m0 mE mE mE m0 m0))
        (leafMatches_two alphaLu betaBus
          (im7 (hoh ⟨5, by decide⟩) hFour (mN 4) mE mE mE mE mE)
          (im7 (hoh ⟨6, by decide⟩) hFour mE mE m0 mE mE m0))
        (leafMatches_two alphaLu betaBus
          (im7 hIsSib hFour (mN 4) mE mE mE mE hPbSib)
          (im7 hIsSib (mAdd hFour m1) (mN 4) mE mE mE mE (mAdd hPbSib m1)))
        (leafMatches_one alphaLu betaBus (im5 (hoh ⟨9, by decide⟩) (mAdd hFour (mN 2)) mE mE mE (mAdd m1 mE)))
        (leafMatches_one alphaLu betaBus (im6 (mNeg (mMul (hoh ⟨11, by decide⟩) mE)) hP0J mE mE mE mE mE))
        (leafMatches_two alphaLu betaBus
          (im6 hPop hP0J mE mE mE mE mE)
          (im3 hMrk mE (mN 240) (mAdd mE (mN 240)))))
      rfl (by simp only [List.cons_append, List.nil_append])

def sDagAuthBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let notC := (1 : Goldilocks) - w 0 9
  let xorIts : List GlBusItem := (List.finRange 8).flatMap fun s =>
    [(1, tagXor, [w 1 ⟨2 * s.val, by omega⟩, 0, w 1 ⟨2 * s.val, by omega⟩]),
     (1, tagXor, [w 1 ⟨2 * s.val + 1, by omega⟩, 0, w 1 ⟨2 * s.val + 1, by omega⟩])]
  let dbLo : Fin 8 → Goldilocks := fun k => w 1 ⟨k.val, by omega⟩
  let dbHi : Fin 8 → Goldilocks := fun k => w 1 ⟨8 + k.val, by omega⟩
  let w0Lo := lo32 dbLo; let w0Hi := hi32 dbLo; let w1Lo := lo32 dbHi; let w1Hi := hi32 dbHi
  let u16At (i : Nat) (hi : i + 1 < 16) : Goldilocks :=
    w 1 ⟨i, by omega⟩ + Goldilocks.ofNat 256 * w 1 ⟨i + 1, by omega⟩
  let ta0 := u16At 0 (by decide); let tb0 := u16At 2 (by decide)
  let td0 := u16At 4 (by decide); let to0 := u16At 6 (by decide)
  let ta1 := u16At 8 (by decide); let tb1 := u16At 10 (by decide)
  let td1 := u16At 12 (by decide); let to1 := u16At 14 (by decide)
  let cVal := w0Lo + Goldilocks.ofNat (2 ^ 32) * w0Hi
  xorIts ++
    [(1, tagXor, [w 0 1, 0, w 0 1]),
     (1, tagXor, [w 0 2, 0, w 0 2]),
     (-1, tagRomChain, [w 0 0]),
     (1, tagRomChain, [w 0 0 + 1]),
     (1, tagRomBlkAuth, [w 0 3, w 0 4]),
     (-(Goldilocks.ofNat 4), tagU64Pack, [Goldilocks.ofNat 8 * w 0 3 + w 0 5, w0Lo, w0Hi, w1Lo, w1Hi]),
     (-notC, tagDagOp, [ta0, tb0, td0, to0]),
     (-notC, tagDagOp, [ta1, tb1, td1, to1]),
     (notC, tagXor, [w 1 15, Goldilocks.ofNat 128, w 1 15 + Goldilocks.ofNat 128]),
     (-(w 0 10), tagExt5Bus, [ta1, cVal, 0, 0, 0, 0])]

theorem sDagAuthBusItems_bounds (w : MacroRow Goldilocks) :
    (sDagAuthBusItems w).length ≤ 35 ∧ ∀ it ∈ sDagAuthBusItems w, it.2.2.length ≤ 16 := by
  unfold sDagAuthBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

theorem sDagAuthLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (sDagAuthLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w)) 16 (sDagAuthBusItems w) := by
  unfold sDagAuthLeaves sDagAuthBusItems
  have hnotC := mSub m1 (mE (b := w 0 9))
  have hlo0 := lo32_embed_toModel (fun j : Fin 8 => w 1 ⟨j.val, by omega⟩)
  have hhi0 := hi32_embed_toModel (fun j : Fin 8 => w 1 ⟨j.val, by omega⟩)
  have hlo1 := lo32_embed_toModel (fun j : Fin 8 => w 1 ⟨8 + j.val, by omega⟩)
  have hhi1 := hi32_embed_toModel (fun j : Fin 8 => w 1 ⟨8 + j.val, by omega⟩)
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_ofFn alphaLu betaBus 8 _ _ fun _ =>
        leafMatches_two alphaLu betaBus (im3 m1 mE m0 mE) (im3 m1 mE m0 mE))
      (am_arr8
        (leafMatches_two alphaLu betaBus (im3 m1 mE m0 mE) (im3 m1 mE m0 mE))
        (leafMatches_two alphaLu betaBus (im1 (mNeg m1) mE) (im1 m1 (mAdd mE m1)))
        (leafMatches_two alphaLu betaBus (im2 m1 mE mE)
          (im5 (mNeg (mN 4)) (mAdd (mMul (mN 8) mE) mE) hlo0 hhi0 hlo1 hhi1))
        (leafMatches_one alphaLu betaBus (im4 (mNeg hnotC) (mAdd mE (mMul (mN 256) mE))
          (mAdd mE (mMul (mN 256) mE)) (mAdd mE (mMul (mN 256) mE)) (mAdd mE (mMul (mN 256) mE))))
        (leafMatches_one alphaLu betaBus (im4 (mNeg hnotC) (mAdd mE (mMul (mN 256) mE))
          (mAdd mE (mMul (mN 256) mE)) (mAdd mE (mMul (mN 256) mE)) (mAdd mE (mMul (mN 256) mE))))
        (leafMatches_one alphaLu betaBus (im3 hnotC mE (mN 128) (mAdd mE (mN 128))))
        (leafMatches_one alphaLu betaBus (im6 (mNeg mE) (mAdd mE (mMul (mN 256) mE))
          (mAdd hlo0 (mMul (mN (2 ^ 32)) hhi0)) m0 m0 m0 m0))
        (leafMatches_empty alphaLu betaBus)))
    (by decide) (by simp only [List.append_nil, List.cons_append, List.nil_append])


end Cryptix.CertiWHIR.Exec.TraceExtract
