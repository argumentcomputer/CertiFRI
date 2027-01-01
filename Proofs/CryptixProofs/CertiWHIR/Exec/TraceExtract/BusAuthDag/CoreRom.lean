import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusAuthDag.SharedAuth

/-!
# Boundary 1, Stage 1F-c (Part 3): `CoreChipAir` v2 Parametric ROM & `TAG_PUB_IO` Extraction (`CoreAirBusCtx`)
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open BusAuthDagInternal
open Finset Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 4. `CoreChipAir` v2 Parametric ROM & `TAG_PUB_IO` Extraction (`CoreAirBusCtx`) -/

/-- Parametric well-formedness predicate for ANY `CoreChipAir` v2 Micro-VM program `prog`. -/
def progWellFormed (prog : Array VmInstr) : Prop :=
  8 ≤ prog.size ∧ prog.size % 8 = 0 ∧ prog.size < pcHaltSentinel ∧
  ∀ i (hi : i < prog.size),
    (prog[i]'hi).op < 256 ∧ (prog[i]'hi).a0 < 256 ∧ (prog[i]'hi).a1 < 256 ∧ (prog[i]'hi).a2 < 256

/-- Extract byte-level `s_Rom` properties (`pc, op, a0..a2, immLo, immHi, slot, blk`). -/
private theorem sRom_row_fields {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {pubEntries : Array SignedPubEntry} (C : CoreAirBusCtx m W pubEntries)
    {g : Fin (2 ^ (m - 2))} (hg : coreRowModeOf (W g) = .sRom) :
    (W g 0 0).toNat < 65536 ∧ (W g 0 5).toNat < 8 ∧
    W g 0 0 = Goldilocks.ofNat 8 * W g 0 4 + W g 0 5 ∧
    (W g 0 9).toNat < 256 ∧ (W g 0 10).toNat < 256 ∧
    (W g 0 11).toNat < 256 ∧ (W g 0 12).toNat < 256 ∧
    (∀ j : Fin 8, (W g 1 ⟨j.val, by omega⟩).toNat < 256) ∧
    lo32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat) +
      2 ^ 32 * hi32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat) < Goldilocks.order := by
  have hsr : selRom (W g) = 1 := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hg
  have hres := C.hSRomRes g
  have hxor : ∀ idx : Fin 14,
      (#[W g 0 1, W g 0 2, W g 0 9, W g 0 10, W g 0 11, W g 0 12,
         W g 1 0, W g 1 1, W g 1 2, W g 1 3, W g 1 4, W g 1 5, W g 1 6, W g 1 7][idx.val]'idx.isLt).toNat < 256 := fun idx =>
    (C.hXorSound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
      unfold coreRowBusItems; dsimp only; rw [hg]; unfold sRomBusItems
      let arr : Array Goldilocks := #[W g 0 1, W g 0 2, W g 0 9, W g 0 10, W g 0 11, W g 0 12,
         W g 1 0, W g 1 1, W g 1 2, W g 1 3, W g 1 4, W g 1 5, W g 1 6, W g 1 7]
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨idx.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hp : idx.val % 2 = 0
      · left; have h2 : 2 * (idx.val / 2) = idx.val := by omega
        have heq : arr[2 * (idx.val / 2)]! = arr[idx.val]'idx.isLt := by rw [h2]; exact getElem!_pos arr idx.val idx.isLt
        change (1, tagXor, [arr[idx.val]'idx.isLt, 0, arr[idx.val]'idx.isLt]) =
          (1, tagXor, [arr[2 * (idx.val / 2)]!, 0, arr[2 * (idx.val / 2)]!])
        rw [heq]
      · right; have h2 : 2 * (idx.val / 2) + 1 = idx.val := by omega
        have heq : arr[2 * (idx.val / 2) + 1]! = arr[idx.val]'idx.isLt := by rw [h2]; exact getElem!_pos arr idx.val idx.isLt
        change (1, tagXor, [arr[idx.val]'idx.isLt, 0, arr[idx.val]'idx.isLt]) =
          (1, tagXor, [arr[2 * (idx.val / 2) + 1]!, 0, arr[2 * (idx.val / 2) + 1]!])
        rw [heq]⟩)).1
  have hb0 : (W g 0 1).toNat < 256 := hxor ⟨0, by decide⟩
  have hb1 : (W g 0 2).toNat < 256 := hxor ⟨1, by decide⟩
  have hop : (W g 0 9).toNat < 256 := hxor ⟨2, by decide⟩
  have ha0 : (W g 0 10).toNat < 256 := hxor ⟨3, by decide⟩
  have ha1 : (W g 0 11).toNat < 256 := hxor ⟨4, by decide⟩
  have ha2 : (W g 0 12).toNat < 256 := hxor ⟨5, by decide⟩
  have hib : ∀ j : Fin 8, (W g 1 ⟨j.val, by omega⟩).toNat < 256 := fun j => by
    fin_cases j
    · exact hxor ⟨6, by decide⟩
    · exact hxor ⟨7, by decide⟩
    · exact hxor ⟨8, by decide⟩
    · exact hxor ⟨9, by decide⟩
    · exact hxor ⟨10, by decide⟩
    · exact hxor ⟨11, by decide⟩
    · exact hxor ⟨12, by decide⟩
    · exact hxor ⟨13, by decide⟩
  have hr0 := gl_mul_eq_zero_of_one hsr (hres _ (by unfold sRomResiduals; exact List.mem_cons_self))
  have hr1 := gl_mul_eq_zero_of_one hsr (hres _ (by unfold sRomResiduals; exact List.mem_cons_of_mem _ List.mem_cons_self))
  have hsb : ∀ c ∈ [W g 0 6, W g 0 7, W g 0 8], c = 0 ∨ c = 1 := fun c hc => by
    have hmul : selRom (W g) * c * (c - 1) = Goldilocks.zero := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact hres _ (by unfold sRomResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hres _ (by unfold sRomResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact hres _ (by unfold sRomResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsr (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hmul; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hr5 := gl_mul_eq_zero_of_one hsr (hres _ (by
    unfold sRomResiduals
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hr6 := gl_mul_eq_zero_of_one hsr (hres _ (by
    unfold sRomResiduals
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hr7 := hres _ (by
    unfold sRomResiduals
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hpcEq : W g 0 0 = Goldilocks.ofNat ((W g 0 1).toNat + 256 * (W g 0 2).toNat) := by
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod hr0
    rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, gl_toZMod_zero,
        sub_eq_zero, gl_toZMod_eq_natCast_toNat (W g 0 1), gl_toZMod_eq_natCast_toNat (W g 0 2),
        toZMod_fieldOfNat] at hz
    rw [toZMod_ofNat]; push_cast; exact hz
  have hpcLt : (W g 0 0).toNat < 65536 := by
    rw [hpcEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]; omega
  have hslotLt : (W g 0 5).toNat < 8 := by
    have hEq5 : W g 0 5 = W g 0 6 + fieldOfNat 2 * W g 0 7 + fieldOfNat 4 * W g 0 8 :=
      gl_toZMod_sub_eq_zero hr5
    rcases hsb (W g 0 6) (by simp) with h6 | h6 <;> rcases hsb (W g 0 7) (by simp) with h7 | h7 <;>
      rcases hsb (W g 0 8) (by simp) with h8 | h8
    all_goals (rw [h6, h7, h8] at hEq5; rw [hEq5]; decide)
  have hblkRel : W g 0 0 = Goldilocks.ofNat 8 * W g 0 4 + W g 0 5 := by
    have h := gl_toZMod_sub_eq_zero hr1
    have h8 : (fieldOfNat 8 : Goldilocks) = Goldilocks.ofNat 8 :=
      toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat])
    rwa [h8] at h
  have hCanon : lo32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat) +
      2 ^ 32 * hi32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat) < Goldilocks.order := by
    let loN := lo32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat)
    let hiN := hi32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat)
    have hloLt : loN < 2 ^ 32 := lo32Nat_lt _ hib
    have hhiLt : hiN < 2 ^ 32 := hi32Nat_lt _ hib
    have hloEq : lo32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩) = Goldilocks.ofNat loN :=
      toZMod_injective (by
        rw [toZMod_lo32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩)
              (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat)
              (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]), toZMod_ofNat])
    have hhiEq : hi32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩) = Goldilocks.ofNat hiN :=
      toZMod_injective (by
        rw [toZMod_hi32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩)
              (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat)
              (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]), toZMod_ofNat])
    have hchk : W g 1 9 = (fieldOfNat 0xFFFFFFFF - Goldilocks.ofNat hiN) * W g 1 8 := by
      have h := (gl_toZMod_sub_eq_zero hr6).symm; rwa [hhiEq] at h
    have hmul0 : Goldilocks.ofNat loN * ((1 : Goldilocks) - W g 1 9) = Goldilocks.zero := by
      have hm0 : selRom (W g) * (lo32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩) * ((1 : Goldilocks) - W g 1 9)) = Goldilocks.zero :=
        toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr7
          rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul] at hz ⊢
          rwa [← mul_assoc])
      have hm := gl_mul_eq_zero_of_one hsr hm0
      rwa [hloEq] at hm
    by_contra hge
    have hhiMax : hiN = 0xFFFFFFFF := by unfold Goldilocks.order at hge; omega
    have hloPos : 1 ≤ loN := by unfold Goldilocks.order at hge; omega
    have hchk0 : W g 1 9 = 0 := by
      rw [hchk, hhiMax]
      exact toZMod_injective (by
        rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, toZMod_fieldOfNat, toZMod_ofNat,
            sub_self, zero_mul, Goldilocks.toZMod_zero])
    rw [hchk0] at hmul0
    have hloZ : Goldilocks.ofNat loN = Goldilocks.ofNat 0 := toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hmul0
      simpa [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one,
             Goldilocks.toZMod_zero, gl_toZMod_zero, toZMod_ofNat] using hz)
    have hlo0 := gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega)
      (by unfold Goldilocks.order; decide) hloZ
    omega
  exact ⟨hpcLt, hslotLt, hblkRel, hop, ha0, ha1, ha2, hib, hCanon⟩

/-- Instantiate `SharedAuthTrace` for `CoreAirBusCtx` (works for BOTH `hop3SignedPubEntries` AND
`hop4SignedPubEntries` via a clean `pubIo` / `pubEntries` witness!). -/
def CoreAirBusCtx.toSharedAuth {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {pubEntries : Array SignedPubEntry} (C : CoreAirBusCtx m W pubEntries)
    (cfg : CoreProgramConfig) (prog : Array VmInstr) (pubIo : PubIoMap)
    (hProgWf : progWellFormed prog)
    (hCfgDig : cfg.progRomDigest64 = progRomDigest64 prog)
    (hPubRomChain : (negSignedPubGlItems pubEntries).filter (fun it => decide (it.2.1 = tagRomChain)) =
      [(1, tagRomChain, [0]), (-1, tagRomChain, [Goldilocks.ofNat (8 * (prog.size / 8))])])
    (hPubIoItems :
      (∀ it ∈ negSignedPubGlItems pubEntries, it.2.1 = tagPubIo → it.1 = -1) ∧
      (∀ k : Fin 4,
        let (lo0, hi0, lo1, hi1) := digest64PairLimbs cfg.progRomDigest64 k.val
        (negSignedPubGlItems pubEntries).filter
          (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) =
          [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val), lo0, hi0, lo1, hi1])]) ∧
      ((negSignedPubGlItems pubEntries).filter
          (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) =
        [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (prog.size / 8 - 1), 0, 0, 0])]) ∧
      (∀ idx v0 v1 v2 v3 : Goldilocks,
        (-1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ negSignedPubGlItems pubEntries →
        (∀ k : Fin 5, idx ≠ Goldilocks.ofNat (romIoBaseFixed + k.val)) →
        pubIo idx.toNat = some (v0, v1, v2, v3))) :
    SharedAuthTrace m W (coreRowBusItems W) (negSignedPubGlItems pubEntries)
      pubIo (encodeRomBytes prog) cfg.progRomDigest64 (prog.size / 8) where
  b2 := C.toSharedBlake2b
  hK_ge := by have := hProgWf.1; omega
  hK_lt := by have := hProgWf.2.1; have := hProgWf.2.2.1; omega
  htargetSz := by rw [encodeRomBytes_size]; have := hProgWf.2.1; omega
  htargetDig := by
    rw [hCfgDig]; rfl
  isAuthRow := fun g => coreRowModeOf (W g) = .sRom
  isDChain := fun g => coreRowModeOf (W g) = .dChain
  isDPub := fun g => coreRowModeOf (W g) = .dPub
  hAuthRow := fun g hg => by
    have hf := sRom_row_fields C hg
    refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, ?_⟩
    · unfold coreRowBusItems; dsimp only; rw [hg]; unfold sRomBusItems
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun it hit => by
          rcases List.mem_flatMap.mp hit with ⟨_, _, hm⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> simp [tagXor, tagRomChain]), List.nil_append]
      simp [tagRomChain, tagRomBlkAuth, tagU64Pack, tagRom]
    · unfold coreRowBusItems; dsimp only; rw [hg]; unfold sRomBusItems
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun it hit => by
          rcases List.mem_flatMap.mp hit with ⟨_, _, hm⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> simp [tagXor, tagRomBlkAuth]), List.nil_append]
      simp [tagRomChain, tagRomBlkAuth, tagU64Pack, tagRom]
  hDChain := fun g hg =>
    ⟨by unfold coreRowBusItems; dsimp only; rw [hg],
     selDChain (W g), (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hg, C.hDChainRes g⟩
  hDPub := fun g hg => by unfold coreRowBusItems; dsimp only; rw [hg]
  hDisjAuthChain := fun g ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  hDisjAuthPub := fun g ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  hDisjChainPub := fun g ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  hRomChainOther := fun g hne => by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq]
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hit
    · exact absurd hmd hne
    · exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit
  hRomBlkOther := fun g hna hnc => by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq]
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hit
    · exact absurd hmd hna
    · exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit
    · exact absurd hmd hnc
    · exact glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit
  hRomHashOther := fun g hnc hnp => by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq]
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit
    · exact absurd hmd hnc
    · exact absurd hmd hnp
  hPubIoOther := fun g hnp it hit htag => by
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit)
    · unfold cpuIoBusItems cpuSharedBusItems at hit
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      have hio := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hb : selCpuIo (W g) * W g 2 0 * (W g 2 0 - 1) = Goldilocks.zero :=
        C.hCpuIoRes g _ (by
          unfold cpuIoResiduals
          exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, rfl⟩))
      exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hio (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hb; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
    · exact absurd htag (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit)
    · exact absurd hmd hnp
  hPubRomChain := hPubRomChain
  hPubNoRomBlk := fun it hit => by
    rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
  hPubNoRomHash := fun it hit => by
    rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
  hPubIoItems := hPubIoItems

/-- Helper: verify `SharedAuthTrace` `pubItems` hypotheses for `hop3SignedPubEntries`! -/
theorem hop3SignedPubEntries_auth_spec (cfg : CoreProgramConfig) (innerVk claim : Digest64)
    (hLenMod : cfg.romLen % 8 = 0) :
    let pubEntries := hop3SignedPubEntries cfg innerVk claim
    (negSignedPubGlItems pubEntries).filter (fun it => decide (it.2.1 = tagRomChain)) =
      [(1, tagRomChain, [0]), (-1, tagRomChain, [Goldilocks.ofNat (8 * (cfg.romLen / 8))])] ∧
    (∀ it ∈ negSignedPubGlItems pubEntries, it.2.1 = tagPubIo → it.1 = -1) ∧
    (∀ k : Fin 4,
      let (lo0, hi0, lo1, hi1) := digest64PairLimbs cfg.progRomDigest64 k.val
      (negSignedPubGlItems pubEntries).filter
        (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) =
        [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val), lo0, hi0, lo1, hi1])]) ∧
    ((negSignedPubGlItems pubEntries).filter
        (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) =
      [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (cfg.romLen / 8 - 1), 0, 0, 0])]) ∧
    (∀ idx v0 v1 v2 v3 : Goldilocks,
      (-1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ negSignedPubGlItems pubEntries →
      (∀ k : Fin 5, idx ≠ Goldilocks.ofNat (romIoBaseFixed + k.val)) →
      hop3PubIoMap innerVk claim idx.toNat = some (v0, v1, v2, v3)) := by
  have h8k : 8 * (cfg.romLen / 8) = cfg.romLen := by omega
  have hstmt0 := stmtPubIo_no_romBase 0 (by decide) innerVk
  have hstmt4 := stmtPubIo_no_romBase 4 (by decide) claim
  have hfiltStmt : ∀ (base : ℕ) (hbase : base + 4 ≤ 16) (d : Digest64) (kf : Fin 5),
      (negSignedPubGlItems (digest64SignedPubEntries base d)).filter
        (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + kf.val)))) = [] := by
    intro base hbase d kf
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq, not_and]
    intro _; exact (stmtPubIo_no_romBase base hbase d it hit).2.2.1 kf
  have hfiltStmtTag : ∀ (base : ℕ) (d : Digest64) (t : ℕ), t ≠ tagPubIo →
      (negSignedPubGlItems (digest64SignedPubEntries base d)).filter (fun it => decide (it.2.1 = t)) = [] := by
    intro base d t hne
    rw [digest64SignedPubEntries_gl_list, List.filter_eq_nil_iff]
    intro it hit; rcases List.mem_map.mp hit with ⟨_, _, rfl⟩; simp [hne.symm]
  have hne4k : ∀ k : Fin 4, Goldilocks.ofNat (romIoBaseFixed + 4) ≠ Goldilocks.ofNat (romIoBaseFixed + k.val) := fun k heq => by
    have hn := gl_ofNat_inj_of_lt
      (by unfold romIoBaseFixed Goldilocks.order; decide)
      (by unfold romIoBaseFixed Goldilocks.order; omega) heq
    have := k.isLt; omega
  have hexpand : negSignedPubGlItems (hop3SignedPubEntries cfg innerVk claim) =
      negSignedPubGlItems (digest64SignedPubEntries 0 innerVk) ++
      negSignedPubGlItems (digest64SignedPubEntries 4 claim) ++
      negSignedPubGlItems (digest64SignedPubEntries romIoBaseFixed cfg.progRomDigest64) ++
      [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (cfg.romLen / 8 - 1), 0, 0, 0]),
       (1, tagCpuExec, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
       (-1, tagCpuExec, [0, Goldilocks.ofNat pcHaltSentinel, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
       (1, tagRomChain, [0]),
       (-1, tagRomChain, [Goldilocks.ofNat cfg.romLen]),
       (1, tagMemInit, [0]),
       (-1, tagMemInit, [Goldilocks.ofNat cfg.memSize])] := by
    unfold hop3SignedPubEntries microVmBoundaryEntries
    simp only [negSignedPubGlItems_append, List.append_assoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hexpand, h8k]
    simp only [List.filter_append, hfiltStmtTag _ _ tagRomChain (by decide), List.nil_append]
    simp [tagPubIo, tagCpuExec, tagRomChain, tagMemInit]
  · rw [hexpand]; intro it hit htag
    simp only [List.mem_append] at hit
    rcases hit with ((h1 | h2) | h3) | h4
    · exact (hstmt0 it h1).1
    · exact (hstmt4 it h2).1
    · rw [digest64SignedPubEntries_gl_list] at h3
      rcases List.mem_map.mp h3 with ⟨_, _, rfl⟩; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | (dsimp only at htag; exact absurd htag (by decide))
  · intro k; rw [hexpand]
    simp only [List.filter_append, hfiltStmt 0 (by decide) innerVk ⟨k.val, by omega⟩,
      hfiltStmt 4 (by decide) claim ⟨k.val, by omega⟩, romDig_filter_head cfg.progRomDigest64 k,
      List.nil_append]
    simp [tagPubIo, tagCpuExec, tagRomChain, tagMemInit, hne4k k]
  · rw [hexpand]
    simp only [List.filter_append, hfiltStmt 0 (by decide) innerVk ⟨4, by decide⟩,
      hfiltStmt 4 (by decide) claim ⟨4, by decide⟩, romDig_filter_head4 cfg.progRomDigest64,
      List.nil_append]
    simp [tagPubIo, tagCpuExec, tagRomChain, tagMemInit]
  · intro idx v0 v1 v2 v3 hit hnoRom
    rw [hexpand] at hit
    simp only [List.mem_append] at hit
    rcases hit with ((h1 | h2) | h3) | h4
    · have hs := (hstmt0 _ h1).2.2.2 idx v0 v1 v2 v3 rfl
      unfold hop3PubIoMap
      have hlt4 : idx.toNat < 4 := hs.2.1
      simp only [hlt4, ↓reduceIte, Nat.sub_zero] at hs ⊢
      rw [hs.2.2]
    · have hs := (hstmt4 _ h2).2.2.2 idx v0 v1 v2 v3 rfl
      unfold hop3PubIoMap
      have hge4 : ¬ idx.toNat < 4 := by omega
      have hlt8 : idx.toNat < 8 := hs.2.1
      simp only [hge4, hlt8, ↓reduceIte]
      rw [hs.2.2]
    · rw [digest64SignedPubEntries_gl_list] at h3
      rcases List.mem_map.mp h3 with ⟨k, _, heq⟩
      have hidx := (List.cons.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
      exact absurd hidx.symm (hnoRom ⟨k.val, by omega⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with h | h | h | h | h | h | h
      · have hidx := (List.cons.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
        exact absurd hidx.symm (hnoRom ⟨4, by decide⟩).symm
      all_goals (have htag := congrArg (fun x : GlBusItem => x.2.1) h; dsimp only at htag; exact absurd htag (by decide))

private theorem rom_pack_word0_eq_u64OfHalves (op a0 a1 a2 pc : ℕ)
    (hop : op < 256) (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (hpc : pc < 2 ^ 32) :
    ((op % 256).toUInt64 ||| ((a0 % 256).toUInt64 <<< (8 : UInt64)) |||
      ((a1 % 256).toUInt64 <<< (16 : UInt64)) ||| ((a2 % 256).toUInt64 <<< (24 : UInt64)) |||
      ((pc % 2 ^ 32).toUInt64 <<< (32 : UInt64))) =
    u64OfHalves (op + 256 * a0 + 65536 * a1 + 16777216 * a2) pc := by
  have hLoLt : op + 256 * a0 + 65536 * a1 + 16777216 * a2 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hop, Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
      Nat.mod_eq_of_lt hpc, u64OfHalves_eq_or_shl32 hLoLt hpc]
  apply congrArg (fun x : UInt64 => x ||| (pc.toUInt64 <<< (32 : UInt64)))
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (op.toUInt64 ||| (a0.toUInt64 <<< (8 : UInt64)) |||
      (a1.toUInt64 <<< (16 : UInt64)) ||| (a2.toUInt64 <<< (24 : UInt64))).toNat =
    (op + 256 * a0 + 65536 * a1 + 16777216 * a2).toUInt64.toNat
  have hsh8 : ∀ (x s : ℕ), x < 256 → s < 32 → (x.toUInt64 <<< s.toUInt64).toNat = x <<< s := fun x s hx hs => by
    have hsT : s.toUInt64.toNat % 64 = s := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hmulLt : x * 2 ^ s < 2 ^ 64 := by
      have hp : 2 ^ s ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : x * 2 ^ s ≤ 255 * 2 ^ 31 := Nat.mul_le_mul (by omega) hp
      omega
    rw [UInt64.toNat_shiftLeft, hsT, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmulLt, ← Nat.shiftLeft_eq]
  rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : op < 2 ^ 64),
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : op + 256 * a0 + 65536 * a1 + 16777216 * a2 < 2 ^ 64),
      show (8 : UInt64) = (8 : ℕ).toUInt64 from rfl,
      show (16 : UInt64) = (16 : ℕ).toUInt64 from rfl,
      show (24 : UInt64) = (24 : ℕ).toUInt64 from rfl,
      hsh8 a0 8 ha0 (by decide), hsh8 a1 16 ha1 (by decide), hsh8 a2 24 ha2 (by decide)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have hb : ∀ (x : ℕ) (k : ℕ), x < 2 ^ 8 → (8 ≤ k → x.testBit k = false) := fun x k hx hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk))
  have hsplit : ∀ (x y j : ℕ), x < 2 ^ 8 → (x + 2 ^ 8 * y).testBit j =
      if j < 8 then x.testBit j else y.testBit (j - 8) := fun x y j hx => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hj : j < 8
    · simp only [hj, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (x + 2 ^ 8 * y) / 2 ^ j = x / 2 ^ j + y * 2 ^ (8 - j) := by
        have : 2 ^ 8 * y = (y * 2 ^ (8 - j)) * 2 ^ j := by
          rw [Nat.mul_assoc, ← Nat.pow_add, show 8 - j + j = 8 by omega, Nat.mul_comm]
        rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
      have hev : 2 ^ (8 - j) % 2 = 0 := by
        have : 2 ^ (8 - j) = 2 * 2 ^ (8 - j - 1) := by
          conv_lhs => rw [show 8 - j = (8 - j - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [this]; omega
      rw [hdiv, Nat.add_mod, Nat.mul_mod, hev, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    · simp only [hj, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (x + 2 ^ 8 * y) / 2 ^ j = y / 2 ^ (j - 8) := by
        rw [show 2 ^ j = 2 ^ 8 * 2 ^ (j - 8) by rw [← Nat.pow_add, show 8 + (j - 8) = j by omega],
            ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 8),
            Nat.div_eq_of_lt hx, Nat.zero_add]
      rw [hdiv]
  have h0 : op + 256 * a0 + 65536 * a1 + 16777216 * a2 =
      op + 2 ^ 8 * (a0 + 2 ^ 8 * (a1 + 2 ^ 8 * a2)) := by omega
  rw [h0, hsplit _ _ i hop]
  by_cases c1 : i < 8
  · simp [c1, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
  · simp only [c1, ↓reduceIte, hb op i hop (by omega), Bool.false_or]
    rw [hsplit _ _ (i - 8) ha0]
    by_cases c2 : i < 16
    · simp [show i - 8 < 8 by omega, show 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
    · simp only [show ¬ i - 8 < 8 by omega, ↓reduceIte, hb a0 (i - 8) ha0 (by omega),
        show 8 ≤ i by omega, decide_true, Bool.and_false, Bool.false_or, show i - 8 - 8 = i - 16 by omega]
      rw [hsplit _ _ (i - 16) ha1]
      by_cases c3 : i < 24
      · simp [show i - 16 < 8 by omega, show 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
      · simp [show ¬ i - 16 < 8 by omega, hb a1 (i - 16) ha1 (by omega),
          show 16 ≤ i by omega, show 24 ≤ i by omega, show i - 16 - 8 = i - 24 by omega]

private theorem core_tagRom_find_sRom {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {pubEntries : Array SignedPubEntry} (C : CoreAirBusCtx m W pubEntries)
    {pc op a0 a1 a2 imm : Goldilocks}
    (hex : (1, tagRom, [pc, op, a0, a1, a2, imm]) ∈ coreTraceBusItems W) :
    ∃ gR : Fin (2 ^ (m - 2)), coreRowModeOf (W gR) = .sRom ∧
      W gR 0 0 = pc ∧ W gR 0 9 = op ∧ W gR 0 10 = a0 ∧ W gR 0 11 = a1 ∧ W gR 0 12 = a2 ∧
      lo32 (fun j : Fin 8 => W gR 1 ⟨j.val, by omega⟩) +
        Goldilocks.ofNat (2 ^ 32) * hi32 (fun j : Fin 8 => W gR 1 ⟨j.val, by omega⟩) = imm := by
  let T := C.toSharedBlake2b
  have h1_ne0 : (1 : Goldilocks) ≠ 0 := by decide
  have h1_nat : (1 : Goldilocks).toNat = 1 := by decide
  obtain ⟨it, _, htag, hvals, gR, hgR, hmemR⟩ :=
    glBus_exists_server_of_const_client T.hwt T.hbal tagRom (by decide)
      [pc, op, a0, a1, a2, imm] rfl (1 : Goldilocks) h1_ne0
      (fun it => ∃ g : Fin (2 ^ (m - 2)), coreRowModeOf (W g) = .sRom ∧ it ∈ coreRowBusItems W g)
      (Or.inl (by rw [h1_nat, one_mul]; exact T.bus_length_lt))
      ⟨_, List.mem_append_left _ hex, rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with htr | hpub
        · rcases List.mem_flatMap.mp htr with ⟨g, _, hm⟩
          have hm0 := hm
          unfold coreRowBusItems at hm; dsimp only at hm
          cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hm
          · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hm)
          · unfold cpuAluBusItems cpuSharedBusItems at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
            · dsimp only at htag; exact absurd htag (by decide)
            · dsimp only at htag; exact absurd htag (by decide)
            · exact Or.inl rfl
            · dsimp only at htag; exact absurd htag (by decide)
            · dsimp only at htag; exact absurd htag (by decide)
            · dsimp only at htag; exact absurd htag (by decide)
          · unfold cpuMemExtBusItems at hm
            rcases List.mem_append.mp hm with hL | hR
            · unfold cpuSharedBusItems at hL
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
              rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
              · exact Or.inl rfl
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
              rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
          · unfold cpuIoBusItems at hm
            rcases List.mem_append.mp hm with hL | hR
            · unfold cpuSharedBusItems at hL
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
              rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
              · exact Or.inl rfl
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
              rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
          · exact Or.inr (Or.inr ⟨g, hmd, hm0⟩)
          · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hm)
        · rcases C.pubItems_tag hpub with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide))
  unfold coreRowBusItems at hmemR; dsimp only at hmemR; rw [hgR] at hmemR
  unfold sRomBusItems at hmemR
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmemR
  rcases hmemR with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl | rfl | rfl)
  all_goals try (dsimp only at htag; exact absurd htag (by decide))
  dsimp only at hvals
  rcases List.cons.inj hvals with ⟨epc, hvals⟩
  rcases List.cons.inj hvals with ⟨eop, hvals⟩
  rcases List.cons.inj hvals with ⟨ea0, hvals⟩
  rcases List.cons.inj hvals with ⟨ea1, hvals⟩
  rcases List.cons.inj hvals with ⟨ea2, hvals⟩
  rcases List.cons.inj hvals with ⟨eimm, _⟩
  exact ⟨gR, hgR, epc, eop, ea0, ea1, ea2, eimm⟩

private theorem core_sRom_hBlk_lt {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64}
    (C : CoreAirBusCtx m W (hop3SignedPubEntries cfg innerVk claim))
    (prog : Array VmInstr) (hProgWf : progWellFormed prog)
    (hCfgLen : cfg.romLen = prog.size) (hCfgDig : cfg.progRomDigest64 = progRomDigest64 prog)
    {gR : Fin (2 ^ (m - 2))} (hgR : coreRowModeOf (W gR) = .sRom) :
    (W gR 0 3).toNat < 2 ^ (m - 4) := by
  classical
  have hSpec := hop3SignedPubEntries_auth_spec cfg innerVk claim (by rw [hCfgLen]; exact hProgWf.2.1)
  rw [hCfgLen] at hSpec
  let A := C.toSharedAuth cfg prog (hop3PubIoMap innerVk claim) hProgWf hCfgDig hSpec.1 hSpec.2
  let T := C.toSharedBlake2b
  have hcnt := A.romBlkAuth_count_eq (W gR 0 3) (W gR 0 4)
  dsimp only at hcnt
  have haPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ W g 0 3 = W gR 0 3 ∧ W g 0 4 = W gR 0 4)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gR, decide_eq_true ⟨hgR, rfl, rfl⟩⟩)
  have hcPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR 0 3 ∧ W g 2 12 = W gR 0 4)).length := by
    omega
  obtain ⟨gC, hgC⟩ := List.length_pos_iff_exists_mem.mp hcPos
  obtain ⟨hcC, h6C, hhC, _⟩ := of_decide_eq_true (List.mem_filter.mp hgC).2
  have h7C := (dChainResidualsWith_rom_blk_sound (W gC) ((C.mode_iff gC).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hcC) (C.hDChainRes gC) h6C).1
  have hIn0 : (-1, tagB2In, [W gC 2 2, Goldilocks.ofNat 0, 0, W gC 0 0, W gC 0 1, W gC 2 0, W gC 2 1]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap (coreRowBusItems W) :=
    List.mem_flatMap.mpr ⟨gC, List.mem_finRange gC, by
      unfold coreRowBusItems; dsimp only; rw [hcC]; unfold dChainBusItems
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, ?_⟩)))))
      simp [h7C]⟩
  have hm1_ne0 : (-1 : Goldilocks) ≠ 0 := by decide
  have hm1_neg : -(-1 : Goldilocks) = 1 := by decide
  obtain ⟨itB, _, htagB, hvalsB, gBI, hgBI, hmemBI⟩ :=
    glBus_exists_server_of_const_client T.hwt T.hbal tagB2In (by decide)
      [W gC 2 2, Goldilocks.ofNat 0, 0, W gC 0 0, W gC 0 1, W gC 2 0, W gC 2 1] rfl (-1 : Goldilocks) hm1_ne0
      (fun it => ∃ g : Fin (2 ^ (m - 2)), selBInit (W g) = 1 ∧ it ∈ coreRowBusItems W g)
      (Or.inr (by rw [hm1_neg, show (1 : Goldilocks).toNat = 1 by decide, one_mul]; exact T.bus_length_lt))
      ⟨_, List.mem_append_left _ hIn0, rfl, rfl, rfl⟩
      (fun it hit ht _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g', _, hm⟩
          rcases T.hB2InOnly g' it hm ht with hm1 | h0 | hBI
          · exact Or.inl hm1
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨g', hBI, hm⟩)
        · exact absurd ht (T.hNoPubInt it h2).2.1)
  rw [(T.hBIRes gBI hgBI).1] at hmemBI
  unfold b2InitBusItems at hmemBI
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmemBI
  rcases hmemBI with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩) | (rfl | rfl | rfl | rfl)
  all_goals try (dsimp only at htagB; exact absurd htagB (by decide))
  all_goals
    dsimp only at hvalsB
    have hhEq := (List.cons.inj hvalsB).1
    rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) gBI] at hhEq
    rw [← hhC, ← hhEq, gl_ofNat_toNat_eq_of_lt (by
      have hlt := gBI.isLt
      have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
      have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
      unfold Goldilocks.order; omega)]
    have hlt := gBI.isLt
    have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
    omega

/-- **Master `CoreChipAir` v2 Parametric `TAG_ROM` & Client `TAG_PUB_IO` Extraction Theorem:**
For ANY well-formed Micro-VM program `prog : Array VmInstr`, given `C : CoreAirBusCtx m W pubEntries`
bound to `hop3SignedPubEntries cfg innerVk claim` with `cfg.romLen = prog.size`,
`cfg.progRomDigest64 = progRomDigest64 prog`, and `¬ BadCoreRomHash W prog`:
1. Every `s_CpuIo` `+1 TAG_PUB_IO` query satisfies `hop3PubIoMap innerVk claim idx.toNat = some (v0, v1, v2, v3)`.
2. Every `+1 TAG_ROM(pc, op, a0, a1, a2, imm)` query in `coreTraceBusItems W` satisfies
   `pc.toNat < prog.size` and matches `prog[pc.toNat]!` field-for-field! -/
theorem CoreAirBusCtx.tagRom_and_pubIo_sound {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64}
    (C : CoreAirBusCtx m W (hop3SignedPubEntries cfg innerVk claim))
    (prog : Array VmInstr)
    (hProgWf : progWellFormed prog)
    (hCfgLen : cfg.romLen = prog.size)
    (hCfgDig : cfg.progRomDigest64 = progRomDigest64 prog)
    (hNoColl : ¬ BadCoreRomHash W prog) :
    (∀ g : Fin (2 ^ (m - 2)), coreRowModeOf (W g) = .sCpuIo →
      ∀ idx v0 v1 v2 v3 : Goldilocks,
        (1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ coreRowBusItems W g →
        hop3PubIoMap innerVk claim idx.toNat = some (v0, v1, v2, v3)) ∧
    (∀ {pc op a0 a1 a2 imm : Goldilocks},
      (1, tagRom, [pc, op, a0, a1, a2, imm]) ∈ coreTraceBusItems W →
      ∃ hpc : pc.toNat < prog.size,
        op = Goldilocks.ofNat (prog[pc.toNat]'hpc).op ∧
        a0 = Goldilocks.ofNat (prog[pc.toNat]'hpc).a0 ∧
        a1 = Goldilocks.ofNat (prog[pc.toNat]'hpc).a1 ∧
        a2 = Goldilocks.ofNat (prog[pc.toNat]'hpc).a2 ∧
        imm = (prog[pc.toNat]'hpc).imm) := by
  have hSpec := hop3SignedPubEntries_auth_spec cfg innerVk claim (by rw [hCfgLen]; exact hProgWf.2.1)
  rw [hCfgLen] at hSpec
  let A := C.toSharedAuth cfg prog (hop3PubIoMap innerVk claim) hProgWf hCfgDig hSpec.1 hSpec.2
  have hPubClient := (A.dPub_unique_and_client_pubIo_sound).2
  have hNoCollA : ¬ BadRomDagHash W A.isDChain (fun g => A.b2.isSM g 0) (encodeRomBytes prog) (prog.size / 8) := by
    have hsm0 : ∀ g, A.b2.isSM g 0 ↔ coreRowModeOf (W g) = .sM0 := fun g => by
      constructor
      · intro h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · cases h
        · cases h
        · cases h
      · intro h; exact Or.inl ⟨rfl, h⟩
    intro hb; apply hNoColl
    exact (badRomDagHash_congr (fun _ => Iff.rfl) hsm0).mp hb
  have hAuthPack := A.authRow_pack_eq_target hNoCollA
  refine ⟨fun g hg idx v0 v1 v2 v3 hmem => hPubClient g (by show coreRowModeOf (W g) ≠ .dPub; rw [hg]; decide) idx v0 v1 v2 v3 hmem, ?_⟩
  intro pc op a0 a1 a2 imm hex
  let T := A.b2
  obtain ⟨gR, hgR, epc, eop, ea0, ea1, ea2, eimm⟩ := core_tagRom_find_sRom C hex
  -- Extract `packTable` equality from `TAG_U64_PACK` on `gR` AND `hAuthPack gR hgR`!
  have hFields := sRom_row_fields C hgR
  have hAuth := hAuthPack gR hgR
  have h8k : 8 * (prog.size / 8) = prog.size := by have := hProgWf.2.1; omega
  have hpcLt : pc.toNat < prog.size := by rw [← epc]; have := hAuth.1; omega
  let ib : Fin 8 → Goldilocks := fun j => W gR 1 ⟨j.val, by omega⟩
  let w0Lo := W gR 0 9 + Goldilocks.ofNat 256 * W gR 0 10 + Goldilocks.ofNat 65536 * W gR 0 11 +
    Goldilocks.ofNat 16777216 * W gR 0 12
  let pid := Goldilocks.ofNat 8 * W gR 0 3 + W gR 0 5
  have hPackMem : (-(Goldilocks.ofNat 4), tagU64Pack, [pid, w0Lo, W gR 0 0, lo32 ib, hi32 ib]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap (coreRowBusItems W) :=
    List.mem_flatMap.mpr ⟨gR, List.mem_finRange gR, by
      unfold coreRowBusItems; dsimp only; rw [hgR]; unfold sRomBusItems
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  obtain ⟨_, _, _, _, _, _, _, _, hPackEq⟩ := T.u64Pack_exact (Or.inl hPackMem)
  have hHBlkLt : (W gR 0 3).toNat < 2 ^ (m - 4) := core_sRom_hBlk_lt C prog hProgWf hCfgLen hCfgDig hgR
  have hPidToNat : pid.toNat = 8 * (W gR 0 3).toNat + (W gR 0 5).toNat := by
    have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
    have h5lt : (W gR 0 5).toNat < 8 := hFields.2.1
    have heq : pid = Goldilocks.ofNat (8 * (W gR 0 3).toNat + (W gR 0 5).toNat) := toZMod_injective (by
      dsimp only [pid]
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat,
          gl_toZMod_eq_natCast_toNat (W gR 0 3), gl_toZMod_eq_natCast_toNat (W gR 0 5)]
      push_cast; ring)
    rw [heq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  rw [hPidToNat, hAuth.2.2.2] at hPackEq
  let ins := prog[(W gR 0 0).toNat]'(by rw [epc]; exact hpcLt)
  have hRomW := encodeRomBytes_word64 prog (idx := (W gR 0 0).toNat) (by rw [epc]; exact hpcLt)
  dsimp only at hRomW
  have hW0Eq : u64OfHalves w0Lo.toNat (W gR 0 0).toNat =
      ((ins.op % 256).toUInt64 ||| ((ins.a0 % 256).toUInt64 <<< (8 : UInt64)) |||
       ((ins.a1 % 256).toUInt64 <<< (16 : UInt64)) ||| ((ins.a2 % 256).toUInt64 <<< (24 : UInt64)) |||
       (((W gR 0 0).toNat % 2 ^ 32).toUInt64 <<< (32 : UInt64))) := by
    have := congrArg Prod.fst hPackEq; rw [hRomW.1] at this; exact this.symm
  have hW1Eq : u64OfHalves (lo32 ib).toNat (hi32 ib).toNat = ins.imm.toNat.toUInt64 := by
    have := congrArg Prod.snd hPackEq; rw [hRomW.2] at this; exact this.symm
  -- Decode `w0Lo` (4 bytes `< 256`) and `imm` (`< Goldilocks.order`)!
  have hw0Lo_nat : w0Lo.toNat =
      (W gR 0 9).toNat + 256 * (W gR 0 10).toNat + 65536 * (W gR 0 11).toNat + 16777216 * (W gR 0 12).toNat := by
    have h9 := hFields.2.2.2.1; have h10 := hFields.2.2.2.2.1
    have h11 := hFields.2.2.2.2.2.1; have h12 := hFields.2.2.2.2.2.2.1
    have heq : w0Lo = Goldilocks.ofNat ((W gR 0 9).toNat + 256 * (W gR 0 10).toNat +
        65536 * (W gR 0 11).toNat + 16777216 * (W gR 0 12).toNat) := toZMod_injective (by
      dsimp only [w0Lo]
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_add,
          Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
          toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat,
          gl_toZMod_eq_natCast_toNat (W gR 0 9), gl_toZMod_eq_natCast_toNat (W gR 0 10),
          gl_toZMod_eq_natCast_toNat (W gR 0 11), gl_toZMod_eq_natCast_toNat (W gR 0 12)]
      push_cast; ring)
    rw [heq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  have hw0Lo_lt : w0Lo.toNat < 2 ^ 32 := by
    have h9 := hFields.2.2.2.1; have h10 := hFields.2.2.2.2.1
    have h11 := hFields.2.2.2.2.2.1; have h12 := hFields.2.2.2.2.2.2.1; omega
  have hpc_lt32 : (W gR 0 0).toNat < 2 ^ 32 := by have := hFields.1; omega
  have hInsWf : ins.op < 256 ∧ ins.a0 < 256 ∧ ins.a1 < 256 ∧ ins.a2 < 256 :=
    hProgWf.2.2.2 (W gR 0 0).toNat (by rw [epc]; exact hpcLt)
  have hInsLoLt : ins.op + 256 * ins.a0 + 65536 * ins.a1 + 16777216 * ins.a2 < 2 ^ 32 := by
    have := hInsWf.1; have := hInsWf.2.1; have := hInsWf.2.2.1; have := hInsWf.2.2.2; omega
  have hRhsLo := rom_pack_word0_eq_u64OfHalves ins.op ins.a0 ins.a1 ins.a2 (W gR 0 0).toNat
    hInsWf.1 hInsWf.2.1 hInsWf.2.2.1 hInsWf.2.2.2 hpc_lt32
  rw [hRhsLo] at hW0Eq
  have hW0Nat := congrArg UInt64.toNat hW0Eq
  have hi0 := hInsWf.1; have hi1 := hInsWf.2.1; have hi2 := hInsWf.2.2.1; have hi3 := hInsWf.2.2.2
  rw [u64OfHalves_toNat _ _ hw0Lo_lt hpc_lt32,
      u64OfHalves_toNat _ _ hInsLoLt hpc_lt32] at hW0Nat
  have hw0LoEq : w0Lo.toNat = ins.op + 256 * ins.a0 + 65536 * ins.a1 + 16777216 * ins.a2 := by omega
  rw [hw0Lo_nat] at hw0LoEq
  have h9 := hFields.2.2.2.1; have h10 := hFields.2.2.2.2.1
  have h11 := hFields.2.2.2.2.2.1; have h12 := hFields.2.2.2.2.2.2.1
  have hOpNat : (W gR 0 9).toNat = ins.op := by omega
  have hA0Nat : (W gR 0 10).toNat = ins.a0 := by omega
  have hA1Nat : (W gR 0 11).toNat = ins.a1 := by omega
  have hA2Nat : (W gR 0 12).toNat = ins.a2 := by omega
  -- Decode `imm`:
  have hibLt : ∀ j : Fin 8, (ib j).toNat < 256 := hFields.2.2.2.2.2.2.2.1
  have hloNatLt : lo32Nat (fun j : Fin 8 => (ib j).toNat) < 2 ^ 32 := lo32Nat_lt _ hibLt
  have hhiNatLt : hi32Nat (fun j : Fin 8 => (ib j).toNat) < 2 ^ 32 := hi32Nat_lt _ hibLt
  have hloEq : (lo32 ib).toNat = lo32Nat (fun j : Fin 8 => (ib j).toNat) := by
    have h := toZMod_lo32 ib (fun j => (ib j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val])
    have heq : lo32 ib = Goldilocks.ofNat (lo32Nat fun j => (ib j).toNat) := toZMod_injective (by rw [h, toZMod_ofNat])
    rw [heq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  have hhiEq : (hi32 ib).toNat = hi32Nat (fun j : Fin 8 => (ib j).toNat) := by
    have h := toZMod_hi32 ib (fun j => (ib j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val])
    have heq : hi32 ib = Goldilocks.ofNat (hi32Nat fun j => (ib j).toNat) := toZMod_injective (by rw [h, toZMod_ofNat])
    rw [heq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  have hW1Nat := congrArg UInt64.toNat hW1Eq
  rw [u64OfHalves_toNat _ _ (by rw [hloEq]; exact hloNatLt) (by rw [hhiEq]; exact hhiNatLt),
      hloEq, hhiEq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by have := Goldilocks.toNat_lt_order ins.imm; unfold Goldilocks.order at *; omega)] at hW1Nat
  have hImmEq : lo32 ib + Goldilocks.ofNat (2 ^ 32) * hi32 ib = ins.imm := by
    apply toZMod_injective
    rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat,
        gl_toZMod_eq_natCast_toNat (lo32 ib), gl_toZMod_eq_natCast_toNat (hi32 ib),
        gl_toZMod_eq_natCast_toNat ins.imm, hloEq, hhiEq]
    have hcast : ((lo32Nat (fun j => (ib j).toNat) + 2 ^ 32 * hi32Nat (fun j => (ib j).toNat) : ℕ) : GoldilocksField) =
        (ins.imm.toNat : GoldilocksField) := by rw [hW1Nat]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  refine ⟨hpcLt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← eop, ← gl_toNat_ofNat_self (W gR 0 9), hOpNat]; simp only [ins, epc]
  · rw [← ea0, ← gl_toNat_ofNat_self (W gR 0 10), hA0Nat]; simp only [ins, epc]
  · rw [← ea1, ← gl_toNat_ofNat_self (W gR 0 11), hA1Nat]; simp only [ins, epc]
  · rw [← ea2, ← gl_toNat_ofNat_self (W gR 0 12), hA2Nat]; simp only [ins, epc]
  · rw [← eimm, hImmEq]; simp only [ins, epc]

end Cryptix.CertiWHIR.Exec.TraceExtract
