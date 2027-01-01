import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusAuthDag.SharedAuth

/-!
# Boundary 1, Stage 1F-c (Part 4): `WhirVerAir` Verbatim `DagSatisfied`, `TAG_DAG_OP`, `TAG_EXT5_BUS`, and `WhirVerChRpc.{rpc0,rpc11,rpc12}`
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

/-! ## 5. `WhirVerAir` Verbatim `DagSatisfied`, `TAG_DAG_OP`, `TAG_EXT5_BUS`, and `WhirVerChRpc.{rpc0,rpc11,rpc12}` -/

/-- Exact satisfaction of one straight-line SSA `WhirVerDag` gate (`td = 0xFFFF` denotes
inversion `reg[ta] * reg[to_] = 1`, else FMA `reg[to_] = reg[ta] * reg[tb] + reg[td]`),
aligned verbatim with `WhirVerSchedule/DagSpec.lean`! -/
def DagGateSat (dagRegs : Nat → GoldilocksExt5) (gate : DagGate) : Prop :=
  if gate.td = dagInvSentinel then
    dagRegs gate.ta * dagRegs gate.to_ = GoldilocksExt5.one
  else
    dagRegs gate.to_ = dagRegs gate.ta * dagRegs gate.tb + dagRegs gate.td

/-- Exact satisfaction of one 16-byte `s_DagAuth` `DagEntry` (`.const` or `.ops`). -/
def DagEntrySat (dagRegs : Nat → GoldilocksExt5) : DagEntry → Prop
  | .const reg val => dagRegs reg = GoldilocksExt5.embed val
  | .ops g0 g1 => DagGateSat dagRegs g0 ∧ DagGateSat dagRegs g1

/-- Exact satisfaction of an entire `WhirVerDag` table against `dagRegs : Nat → GoldilocksExt5`. -/
def DagSatisfied (dag : Array DagEntry) (dagRegs : Nat → GoldilocksExt5) : Prop :=
  ∀ i (hi : i < dag.size), DagEntrySat dagRegs (dag[i]'hi)

/-- Pure static SSA well-formedness of a `WhirVerDag` table `dag : Array DagEntry` (allows
`padDagTo8` repeated `.const 0 Goldilocks.zero` padding while ensuring every `.ops` gate has
a unique output register `< dagInvSentinel`, disjoint from all `.const` registers, and
`g1.to_ < 32768` so byte 15 `< 128 ≠ 255`). -/
def DagEntriesSsa (dag : Array DagEntry) : Prop :=
  8 ≤ dag.size ∧ dag.size % 8 = 0 ∧ dag.size < pcHaltSentinel ∧
  (∀ i (hi : i < dag.size), match dag[i]'hi with
    | .const reg _ => reg < dagInvSentinel
    | .ops g0 g1 =>
        g0.ta < 65536 ∧ g0.tb < 65536 ∧ g0.td < 65536 ∧ g0.to_ < dagInvSentinel ∧
        g1.ta < 65536 ∧ g1.tb < 65536 ∧ g1.td < 65536 ∧ g1.to_ < 32768 ∧
        g0.to_ ≠ g1.to_) ∧
  (∀ i (hi : i < dag.size) j (hj : j < dag.size),
    match dag[i]'hi, dag[j]'hj with
    | .const r1 v1, .const r2 v2 => r1 = r2 → v1 = v2
    | .const r _, .ops g0 g1 => r ≠ g0.to_ ∧ r ≠ g1.to_
    | .ops g0 g1, .const r _ => g0.to_ ≠ r ∧ g1.to_ ≠ r
    | .ops a0 a1, .ops b0 b1 =>
        i ≠ j → a0.to_ ≠ b0.to_ ∧ a0.to_ ≠ b1.to_ ∧ a1.to_ ≠ b0.to_ ∧ a1.to_ ≠ b1.to_)

/-- Single-assignment & disjoint-register discipline for `OP_CH_DAG_PUSH` (`fsmChOh 11 = 1`):
every pushed witness register `p0 + j` is disjoint from `dagInvSentinel` (`0xFFFF`) and from all
`.const`/`.ops` output registers in `dag`, and any two pushes to the same register push the same value. -/
def WhirVerDagPushOk {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (dag : Array DagEntry) : Prop :=
  (∀ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .sFsmCh →
    fsmChOh (W g) ⟨11, by decide⟩ = 1 →
    let r := (W g 1 18 + W g 1 4).toNat
    r ≠ dagInvSentinel ∧
    ∀ i (hi : i < dag.size), match dag[i]'hi with
      | .const reg _ => r ≠ reg
      | .ops g0 g1 => r ≠ g0.to_ ∧ r ≠ g1.to_) ∧
  (∀ g1 g2 : Fin (2 ^ (m - 2)),
    whirVerRowModeOf (W g1) = .sFsmCh → fsmChOh (W g1) ⟨11, by decide⟩ = 1 →
    whirVerRowModeOf (W g2) = .sFsmCh → fsmChOh (W g2) ⟨11, by decide⟩ = 1 →
    W g1 1 18 + W g1 1 4 = W g2 1 18 + W g2 1 4 →
    (⟨W g1 2 0, W g1 2 1, W g1 2 2, W g1 2 3, W g1 2 4⟩ : GoldilocksExt5) =
    ⟨W g2 2 0, W g2 2 1, W g2 2 2, W g2 2 3, W g2 2 4⟩)

/-- Canonical `dagRegs : Nat → GoldilocksExt5` extracted directly from a committed `WhirVerAir`
trace `W` and its authenticated `dag : Array DagEntry`. -/
noncomputable def dagRegsOfTrace {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (dag : Array DagEntry) (r : ℕ) : GoldilocksExt5 :=
  by classical
    exact
      if hPush : ∃ g : Fin (2 ^ (m - 2)),
          whirVerRowModeOf (W g) = .sFsmCh ∧ fsmChOh (W g) ⟨11, by decide⟩ = 1 ∧
          (W g 1 18 + W g 1 4).toNat = r then
        let g := Classical.choose hPush
        ⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩
      else if hConst : ∃ (i : ℕ) (hi : i < dag.size) (val : Goldilocks),
          dag[i]'hi = .const r val then
        GoldilocksExt5.embed (Classical.choose (Classical.choose_spec (Classical.choose_spec hConst)))
      else if hOp : ∃ (g : Fin (2 ^ (m - 2))) (k : Fin 3),
          whirVerRowModeOf (W g) = .sE ∧
          (k.val = 0 ∨ ext5InvMode (W g) = 0) ∧
          (W g 3 ⟨12 + k.val, by omega⟩).toNat = r then
        let g := Classical.choose hOp
        let k := Classical.choose (Classical.choose_spec hOp)
        let invM := ext5InvMode (W g)
        let norm := (1 : Goldilocks) - invM
        if k.val = 0 then
          ⟨norm * W g 0 15 + invM * W g 0 5, norm * W g 0 16 + invM * W g 0 6,
           norm * W g 0 17 + invM * W g 0 7, norm * W g 0 18 + invM * W g 0 8,
           norm * W g 0 19 + invM * W g 0 9⟩
        else
          let bk : Fin 4 := ⟨k.val, by omega⟩
          ⟨W g bk 15, W g bk 16, W g bk 17, W g bk 18, W g bk 19⟩
      else
        GoldilocksExt5.zero

/-- Extract byte-level & flag properties of one `s_DagAuth` macro-row! -/
private theorem sDagAuth_row_fields {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}
    (C : WhirVerAirBusCtx m phaseTable W pubEntries)
    {g : Fin (2 ^ (m - 2))} (hg : whirVerRowModeOf (W g) = .sDagAuth) :
    (W g 0 0).toNat < 65536 ∧ (W g 0 5).toNat < 8 ∧
    W g 0 0 = Goldilocks.ofNat 8 * W g 0 4 + W g 0 5 ∧
    (W g 0 9 = 0 ∨ W g 0 9 = 1) ∧
    (W g 0 9 = 0 → W g 0 10 = 0 ∧ (W g 1 15).toNat < 128) ∧
    (W g 0 9 = 1 → W g 1 15 = Goldilocks.ofNat 255 ∧
      lo32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat) +
        2 ^ 32 * hi32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat) < Goldilocks.order) ∧
    (∀ k : Fin 16, (W g 1 ⟨k.val, by omega⟩).toNat < 256) := by
  have hsd : selDagAuth (W g) = 1 := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hg
  have hres := C.hSDagAuthRes g
  have hbyte : ∀ k : Fin 16, (W g 1 ⟨k.val, by omega⟩).toNat < 256 := fun k =>
    (C.hXorSound (b := 0) (c := W g 1 ⟨k.val, by omega⟩) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
      unfold whirVerRowBusItems; dsimp only; rw [hg]; unfold sDagAuthBusItems
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hp : k.val % 2 = 0
      · left
        have h2 : (⟨2 * (k.val / 2), by omega⟩ : Fin 20) = ⟨k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        change ((1 : Goldilocks), tagXor, [W g 1 ⟨k.val, by omega⟩, 0, W g 1 ⟨k.val, by omega⟩]) =
          ((1 : Goldilocks), tagXor, [W g 1 ⟨2 * (k.val / 2), by omega⟩, 0, W g 1 ⟨2 * (k.val / 2), by omega⟩])
        rw [h2]
      · right
        have h2 : (⟨2 * (k.val / 2) + 1, by omega⟩ : Fin 20) = ⟨k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        change ((1 : Goldilocks), tagXor, [W g 1 ⟨k.val, by omega⟩, 0, W g 1 ⟨k.val, by omega⟩]) =
          ((1 : Goldilocks), tagXor, [W g 1 ⟨2 * (k.val / 2) + 1, by omega⟩, 0, W g 1 ⟨2 * (k.val / 2) + 1, by omega⟩])
        rw [h2]⟩)).1
  have hib0 : (W g 0 1).toNat < 256 :=
    (C.hXorSound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
      unfold whirVerRowBusItems; dsimp only; rw [hg]; unfold sDagAuthBusItems
      exact List.mem_append_right _ List.mem_cons_self⟩)).1
  have hib1 : (W g 0 2).toNat < 256 :=
    (C.hXorSound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
      unfold whirVerRowBusItems; dsimp only; rw [hg]; unfold sDagAuthBusItems
      exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)).1
  have hr0 := gl_mul_eq_zero_of_one hsd (hres _ (by unfold sDagAuthResiduals; exact List.mem_cons_self))
  have hr1 := gl_mul_eq_zero_of_one hsd (hres _ (by unfold sDagAuthResiduals; exact List.mem_cons_of_mem _ List.mem_cons_self))
  have hsb : ∀ c ∈ [W g 0 6, W g 0 7, W g 0 8], c = 0 ∨ c = 1 := fun c hc => by
    have hmul : selDagAuth (W g) * c * (c - 1) = Goldilocks.zero := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact hres _ (by unfold sDagAuthResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hres _ (by unfold sDagAuthResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact hres _ (by unfold sDagAuthResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsd (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hmul; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hr5 := gl_mul_eq_zero_of_one hsd (hres _ (by
    unfold sDagAuthResiduals
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hr6 : selDagAuth (W g) * W g 0 9 * (W g 0 9 - 1) = Goldilocks.zero :=
    hres _ (by
      unfold sDagAuthResiduals
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hr7 : selDagAuth (W g) * ((1 : Goldilocks) - W g 0 9) * W g 0 10 = Goldilocks.zero :=
    hres _ (by
      unfold sDagAuthResiduals
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hr8 : selDagAuth (W g) * W g 0 9 * (W g 1 15 - fieldOfNat 255) = Goldilocks.zero :=
    hres _ (by
      unfold sDagAuthResiduals
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  have hr9 := gl_mul_eq_zero_of_one hsd (hres _ (by
    unfold sDagAuthResiduals
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
  have hr10 := hres _ (by
    unfold sDagAuthResiduals
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
  have hidxEq : W g 0 0 = Goldilocks.ofNat ((W g 0 1).toNat + 256 * (W g 0 2).toNat) := by
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod hr0
    rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, gl_toZMod_zero,
        sub_eq_zero, gl_toZMod_eq_natCast_toNat (W g 0 1), gl_toZMod_eq_natCast_toNat (W g 0 2),
        toZMod_fieldOfNat] at hz
    rw [toZMod_ofNat]; push_cast; exact hz
  have hidxLt : (W g 0 0).toNat < 65536 := by
    rw [hidxEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]; omega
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
  have hIsCBool : W g 0 9 = 0 ∨ W g 0 9 = 1 :=
    gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsd (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr6; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  refine ⟨hidxLt, hslotLt, hblkRel, hIsCBool, fun h0 => ?_, fun h1 => ?_, hbyte⟩
  · have hmul0 : W g 0 10 = 0 := by
      have h1sub : (1 : Goldilocks) - W g 0 9 = 1 := by rw [h0]; decide
      have hm0 : selDagAuth (W g) * (((1 : Goldilocks) - W g 0 9) * W g 0 10) = Goldilocks.zero :=
        toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr7
          rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul] at hz ⊢
          rwa [← mul_assoc])
      have hm := gl_mul_eq_zero_of_one hsd hm0
      rw [h1sub] at hm; exact gl_mul_eq_zero_of_one rfl hm
    have hlt128 : (W g 1 15).toNat < 128 := by
      have h1sub : (1 : Goldilocks) - W g 0 9 = 1 := by rw [h0]; decide
      have hmemX : (1, tagXor, [W g 1 15, Goldilocks.ofNat 128, W g 1 15 + Goldilocks.ofNat 128]) ∈
          whirVerTraceBusItems phaseTable W :=
        List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
          unfold whirVerRowBusItems; dsimp only; rw [hg]; unfold sDagAuthBusItems
          rw [h1sub]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))))))))⟩
      exact tagXor_lt_128 (C.hXorSound hmemX)
    exact ⟨hmul0, hlt128⟩
  · have hb15 : W g 1 15 = Goldilocks.ofNat 255 := by
      have hm0 : selDagAuth (W g) * (W g 0 9 * (W g 1 15 - fieldOfNat 255)) = Goldilocks.zero :=
        toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr8
          rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul] at hz ⊢
          rwa [← mul_assoc])
      have hm := gl_mul_eq_zero_of_one hsd hm0
      rw [h1] at hm
      have h255 : (fieldOfNat 255 : Goldilocks) = Goldilocks.ofNat 255 :=
        toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat])
      rw [h255] at hm
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one rfl hm)
    have hib : ∀ j : Fin 8, (W g 1 ⟨j.val, by omega⟩).toNat < 256 := fun j => hbyte ⟨j.val, by omega⟩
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
    have hchk : W g 0 12 = (fieldOfNat 0xFFFFFFFF - Goldilocks.ofNat hiN) * W g 0 11 := by
      have h := (gl_toZMod_sub_eq_zero hr9).symm; rwa [hhiEq] at h
    have hmul0 : Goldilocks.ofNat loN * ((1 : Goldilocks) - W g 0 12) = Goldilocks.zero := by
      have hm0 : selDagAuth (W g) * (lo32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩) * (W g 0 9 - W g 0 12)) = Goldilocks.zero :=
        toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr10
          rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul] at hz ⊢
          rwa [← mul_assoc])
      have hm := gl_mul_eq_zero_of_one hsd hm0
      rwa [h1, hloEq] at hm
    have hltOrd : loN + 2 ^ 32 * hiN < Goldilocks.order := by
      by_contra hge
      have hhiMax : hiN = 0xFFFFFFFF := by unfold Goldilocks.order at hge; omega
      have hloPos : 1 ≤ loN := by unfold Goldilocks.order at hge; omega
      have hchk0 : W g 0 12 = 0 := by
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
    exact ⟨hb15, hltOrd⟩

/-- Helper: verify `SharedAuthTrace` `pubItems` hypotheses for `hop4WhirVerSignedPubEntriesOpt`! -/
theorem hop4WhirVerSignedPubEntriesOpt_auth_spec (cfg : WhirVerConfig)
    (innerVk claim hop3Vk : Digest64) (hop4aVk? : Option Digest64)
    (hLenMod : cfg.dagLen % 8 = 0) :
    let pubEntries := hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?
    (negSignedPubGlItems pubEntries).filter (fun it => decide (it.2.1 = tagRomChain)) =
      [(1, tagRomChain, [0]), (-1, tagRomChain, [Goldilocks.ofNat (8 * (cfg.dagLen / 8))])] ∧
    (∀ it ∈ negSignedPubGlItems pubEntries, it.2.1 = tagPubIo → it.1 = -1) ∧
    (∀ k : Fin 4,
      let (lo0, hi0, lo1, hi1) := digest64PairLimbs cfg.innerDagDigest64 k.val
      (negSignedPubGlItems pubEntries).filter
        (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) =
        [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val), lo0, hi0, lo1, hi1])]) ∧
    ((negSignedPubGlItems pubEntries).filter
        (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) =
      [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (cfg.dagLen / 8 - 1), 0, 0, 0])]) ∧
    (∀ idx v0 v1 v2 v3 : Goldilocks,
      (-1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ negSignedPubGlItems pubEntries →
      (∀ k : Fin 5, idx ≠ Goldilocks.ofNat (romIoBaseFixed + k.val)) →
      hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk? idx.toNat = some (v0, v1, v2, v3)) := by
  have h8k : 8 * (cfg.dagLen / 8) = cfg.dagLen := by omega
  have hstmt0 := stmtPubIo_no_romBase 0 (by decide) innerVk
  have hstmt4 := stmtPubIo_no_romBase 4 (by decide) claim
  have hstmt8 := stmtPubIo_no_romBase 8 (by decide) hop3Vk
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
  let optGl : List GlBusItem := match hop4aVk? with
    | none => []
    | some h4a => negSignedPubGlItems (digest64SignedPubEntries 12 h4a)
  have hexpand : negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) =
      negSignedPubGlItems (digest64SignedPubEntries 0 innerVk) ++
      negSignedPubGlItems (digest64SignedPubEntries 4 claim) ++
      negSignedPubGlItems (digest64SignedPubEntries 8 hop3Vk) ++
      optGl ++
      negSignedPubGlItems (digest64SignedPubEntries romIoBaseFixed cfg.innerDagDigest64) ++
      [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (cfg.dagLen / 8 - 1), 0, 0, 0]),
       (1, tagFsmExec, List.replicate 16 0),
       (-1, tagFsmExec, 0 :: Goldilocks.ofNat fsmHaltSentinel :: List.replicate 14 0),
       (1, tagRomChain, [0]),
       (-1, tagRomChain, [Goldilocks.ofNat cfg.dagLen]),
       (1, tagMemInit, [0]),
       (-1, tagMemInit, [Goldilocks.ofNat cfg.memSize])] := by
    unfold hop4WhirVerSignedPubEntriesOpt whirVerBoundaryEntries
    cases hop4aVk? <;> simp only [optGl, negSignedPubGlItems_append, List.append_assoc] <;> rfl
  have hoptFiltTag : optGl.filter (fun it => decide (it.2.1 = tagRomChain)) = [] := by
    cases hop4aVk? with
    | none => rfl
    | some h4a => exact hfiltStmtTag 12 h4a tagRomChain (by decide)
  have hoptFiltK : ∀ kf : Fin 5, optGl.filter
      (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + kf.val)))) = [] := by
    intro kf; cases hop4aVk? with
    | none => rfl
    | some h4a => exact hfiltStmt 12 (by decide) h4a kf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hexpand, h8k]
    simp only [List.filter_append, hfiltStmtTag _ _ tagRomChain (by decide), hoptFiltTag, List.nil_append]
    simp [tagPubIo, tagFsmExec, tagRomChain, tagMemInit]
  · rw [hexpand]; intro it hit htag
    simp only [List.mem_append] at hit
    rcases hit with ((((h1 | h2) | h3) | hopt) | h4) | h5
    · exact (hstmt0 it h1).1
    · exact (hstmt4 it h2).1
    · exact (hstmt8 it h3).1
    · dsimp only [optGl] at hopt
      cases hopt4 : hop4aVk? <;> rw [hopt4] at hopt
      · cases hopt
      · exact (stmtPubIo_no_romBase 12 (by decide) _ it hopt).1
    · rw [digest64SignedPubEntries_gl_list] at h4
      rcases List.mem_map.mp h4 with ⟨_, _, rfl⟩; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | (dsimp only at htag; exact absurd htag (by decide))
  · intro k; rw [hexpand]
    simp only [List.filter_append, hfiltStmt 0 (by decide) innerVk ⟨k.val, by omega⟩,
      hfiltStmt 4 (by decide) claim ⟨k.val, by omega⟩,
      hfiltStmt 8 (by decide) hop3Vk ⟨k.val, by omega⟩,
      hoptFiltK ⟨k.val, by omega⟩, romDig_filter_head cfg.innerDagDigest64 k, List.nil_append]
    simp [tagPubIo, tagFsmExec, tagRomChain, tagMemInit, hne4k k]
  · rw [hexpand]
    simp only [List.filter_append, hfiltStmt 0 (by decide) innerVk ⟨4, by decide⟩,
      hfiltStmt 4 (by decide) claim ⟨4, by decide⟩,
      hfiltStmt 8 (by decide) hop3Vk ⟨4, by decide⟩,
      hoptFiltK ⟨4, by decide⟩, romDig_filter_head4 cfg.innerDagDigest64, List.nil_append]
    simp [tagPubIo, tagFsmExec, tagRomChain, tagMemInit]
  · intro idx v0 v1 v2 v3 hit hnoRom
    rw [hexpand] at hit
    simp only [List.mem_append] at hit
    rcases hit with ((((h1 | h2) | h3) | hopt) | h4) | h5
    · have hs := (hstmt0 _ h1).2.2.2 idx v0 v1 v2 v3 rfl
      unfold hop4PubIoMapOpt
      simp only [hs.2.1, ↓reduceIte, Nat.sub_zero] at hs ⊢; rw [hs.2.2]
    · have hs := (hstmt4 _ h2).2.2.2 idx v0 v1 v2 v3 rfl
      unfold hop4PubIoMapOpt
      have hge4 : ¬ idx.toNat < 4 := by omega
      simp only [hge4, hs.2.1, ↓reduceIte]; rw [hs.2.2]
    · have hs := (hstmt8 _ h3).2.2.2 idx v0 v1 v2 v3 rfl
      unfold hop4PubIoMapOpt
      have hge4 : ¬ idx.toNat < 4 := by omega
      have hge8 : ¬ idx.toNat < 8 := by omega
      simp only [hge4, hge8, hs.2.1, ↓reduceIte]; rw [hs.2.2]
    · dsimp only [optGl] at hopt
      cases hopt4 : hop4aVk? <;> rw [hopt4] at hopt
      · cases hopt
      · rename_i h4a
        have hs := (stmtPubIo_no_romBase 12 (by decide) h4a _ hopt).2.2.2 idx v0 v1 v2 v3 rfl
        unfold hop4PubIoMapOpt
        have hge4 : ¬ idx.toNat < 4 := by omega
        have hge8 : ¬ idx.toNat < 8 := by omega
        have hge12 : ¬ idx.toNat < 12 := by omega
        simp only [hge4, hge8, hge12, hs.2.1, ↓reduceIte]; rw [hs.2.2]
    · rw [digest64SignedPubEntries_gl_list] at h4
      rcases List.mem_map.mp h4 with ⟨k, _, heq⟩
      have hidx := (List.cons.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
      exact absurd hidx.symm (hnoRom ⟨k.val, by omega⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with h | h | h | h | h | h | h
      · have hidx := (List.cons.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
        exact absurd hidx.symm (hnoRom ⟨4, by decide⟩).symm
      all_goals (have htag := congrArg (fun x : GlBusItem => x.2.1) h; dsimp only at htag; exact absurd htag (by decide))

/-- Instantiate `SharedAuthTrace` for `WhirVerAirBusCtx` (`Hop 4a` / `Hop 4b` direct & bridged)! -/
def WhirVerAirBusCtx.toSharedAuth {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {cfg : WhirVerConfig}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (dag : Array DagEntry)
    (hSsa : DagEntriesSsa dag)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag) :
    SharedAuthTrace m W (whirVerRowBusItems phaseTable W)
      (negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
      (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?)
      (encodeDagBytes dag) cfg.innerDagDigest64 (dag.size / 8) where
  b2 := C.toSharedBlake2b
  hK_ge := by have := hSsa.1; omega
  hK_lt := by have := hSsa.2.1; have := hSsa.2.2.1; omega
  htargetSz := by rw [encodeDagBytes_size]; have := hSsa.2.1; omega
  htargetDig := by rw [hCfgDig]; rfl
  isAuthRow := fun g => whirVerRowModeOf (W g) = .sDagAuth
  isDChain := fun g => whirVerRowModeOf (W g) = .dChain
  isDPub := fun g => whirVerRowModeOf (W g) = .dPub
  hAuthRow := fun g hg => by
    have hf := sDagAuth_row_fields C hg
    refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, ?_⟩
    · unfold whirVerRowBusItems; dsimp only; rw [hg]; unfold sDagAuthBusItems
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun it hit => by
          rcases List.mem_flatMap.mp hit with ⟨_, _, hm⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> simp [tagXor, tagRomChain]), List.nil_append]
      simp [tagXor, tagRomChain, tagRomBlkAuth, tagU64Pack, tagDagOp, tagExt5Bus]
    · unfold whirVerRowBusItems; dsimp only; rw [hg]; unfold sDagAuthBusItems
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun it hit => by
          rcases List.mem_flatMap.mp hit with ⟨_, _, hm⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> simp [tagXor, tagRomBlkAuth]), List.nil_append]
      simp [tagXor, tagRomChain, tagRomBlkAuth, tagU64Pack, tagDagOp, tagExt5Bus]
  hDChain := fun g hg =>
    ⟨by unfold whirVerRowBusItems; dsimp only; rw [hg],
     selT (W g) * selWhirVerSub (W g) ⟨12, by decide⟩,
     (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hg, C.hDChainRes g⟩
  hDPub := fun g hg => by unfold whirVerRowBusItems; dsimp only; rw [hg]
  hDisjAuthChain := fun g ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  hDisjAuthPub := fun g ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  hDisjChainPub := fun g ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  hRomChainOther := fun g hne => by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq]
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit
    · exact glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hit
    · exact absurd hmd hne
    · exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit
  hRomBlkOther := fun g hna hnc => by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq]
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit
    · exact glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hit
    · exact absurd hmd hna
    · exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit
    · exact absurd hmd hnc
    · exact glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit
  hRomHashOther := fun g hnc hnp => by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq]
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit
    · exact glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit
    · exact absurd hmd hnc
    · exact absurd hmd hnp
  hPubIoOther := fun g hnp it hit htag => by
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit)
    · unfold fsmChBusItems fsmHeaderBusItems at hit
      rcases List.mem_append.mp hit with hL | hR
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
        rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals try (dsimp only at htag; exact absurd htag (by decide))
        exact C.fsmChOh_bool hmd ⟨0, by decide⟩
    · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit)
    · exact absurd hmd hnp
  hPubRomChain := by
    have h := (hop4WhirVerSignedPubEntriesOpt_auth_spec cfg innerVk claim hop3Vk hop4aVk?
      (by rw [hCfgLen]; exact hSsa.2.1)).1
    rwa [hCfgLen] at h
  hPubNoRomBlk := fun it hit => by
    rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
  hPubNoRomHash := fun it hit => by
    rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
  hPubIoItems := by
    have h := (hop4WhirVerSignedPubEntriesOpt_auth_spec cfg innerVk claim hop3Vk hop4aVk?
      (by rw [hCfgLen]; exact hSsa.2.1)).2
    rwa [hCfgLen] at h

private theorem ext5DagBusItems_mem_reads (w : MacroRow Goldilocks)
    (h0 : ext5InvMode w = 0) (k : Fin 3) :
    (1, tagExt5Bus, [w 3 ⟨3 + k.val, by omega⟩,
      w ⟨k.val, by omega⟩ 0, w ⟨k.val, by omega⟩ 1, w ⟨k.val, by omega⟩ 2,
      w ⟨k.val, by omega⟩ 3, w ⟨k.val, by omega⟩ 4]) ∈ ext5DagBusItems w ∧
    (1, tagExt5Bus, [w 3 ⟨6 + k.val, by omega⟩,
      w ⟨k.val, by omega⟩ 5, w ⟨k.val, by omega⟩ 6, w ⟨k.val, by omega⟩ 7,
      w ⟨k.val, by omega⟩ 8, w ⟨k.val, by omega⟩ 9]) ∈ ext5DagBusItems w ∧
    (1, tagExt5Bus, [w 3 ⟨9 + k.val, by omega⟩,
      w ⟨k.val, by omega⟩ 10, w ⟨k.val, by omega⟩ 11, w ⟨k.val, by omega⟩ 12,
      w ⟨k.val, by omega⟩ 13, w ⟨k.val, by omega⟩ 14]) ∈ ext5DagBusItems w := by
  have hnorm : (1 : Goldilocks) - ext5InvMode w = 1 := by rw [h0]; decide
  unfold ext5DagBusItems; dsimp only; rw [hnorm]
  fin_cases k
  · refine ⟨?_, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · refine ⟨?_, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · refine ⟨?_, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

private theorem ext5FmaBank_sound (w : MacroRow Goldilocks) (hsE : selE w = 1)
    (hExt5Res : ∀ r ∈ ext5DagResiduals w, r = Goldilocks.zero) (bk : Fin 3) :
    ext5OfCoords (ext5Out w bk) =
      ext5OfCoords (ext5A w bk) * ext5OfCoords (ext5B w bk) + ext5OfCoords (ext5D w bk) := by
  apply ext5Fma_refines_mul_add
  intro r hr
  rw [← hsE] at hr
  unfold ext5DagResiduals at hExt5Res
  fin_cases bk
  · exact hExt5Res r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))))
  · exact hExt5Res r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))))
  · exact hExt5Res r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))

private theorem whirVer_sDagAuth_row_decoded {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {cfg : WhirVerConfig}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (dag : Array DagEntry) (hSsa : DagEntriesSsa dag)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hNoColl : ¬ BadWhirVerDagHash W dag) :
    ∀ gR : Fin (2 ^ (m - 2)), whirVerRowModeOf (W gR) = .sDagAuth →
      ∃ hidx : (W gR 0 0).toNat < dag.size,
        match dag[(W gR 0 0).toNat]'hidx with
        | .const reg val =>
            W gR 0 9 = 1 ∧
            W gR 1 8 + Goldilocks.ofNat 256 * W gR 1 9 = Goldilocks.ofNat reg ∧
            lo32 (fun j : Fin 8 => W gR 1 ⟨j.val, by omega⟩) +
              Goldilocks.ofNat (2 ^ 32) * hi32 (fun j : Fin 8 => W gR 1 ⟨j.val, by omega⟩) = val
        | .ops g0 g1 =>
            W gR 0 9 = 0 ∧ W gR 0 10 = 0 ∧
            W gR 1 0 + Goldilocks.ofNat 256 * W gR 1 1 = Goldilocks.ofNat g0.ta ∧
            W gR 1 2 + Goldilocks.ofNat 256 * W gR 1 3 = Goldilocks.ofNat g0.tb ∧
            W gR 1 4 + Goldilocks.ofNat 256 * W gR 1 5 = Goldilocks.ofNat g0.td ∧
            W gR 1 6 + Goldilocks.ofNat 256 * W gR 1 7 = Goldilocks.ofNat g0.to_ ∧
            W gR 1 8 + Goldilocks.ofNat 256 * W gR 1 9 = Goldilocks.ofNat g1.ta ∧
            W gR 1 10 + Goldilocks.ofNat 256 * W gR 1 11 = Goldilocks.ofNat g1.tb ∧
            W gR 1 12 + Goldilocks.ofNat 256 * W gR 1 13 = Goldilocks.ofNat g1.td ∧
            W gR 1 14 + Goldilocks.ofNat 256 * W gR 1 15 = Goldilocks.ofNat g1.to_ := by
  classical
  let A := C.toSharedAuth dag hSsa hCfgLen hCfgDig
  let T := C.toSharedBlake2b
  have hNoCollA : ¬ BadRomDagHash W A.isDChain (fun g => A.b2.isSM g 0) (encodeDagBytes dag) (dag.size / 8) := by
    have hsm0 : ∀ g, A.b2.isSM g 0 ↔ whirVerRowModeOf (W g) = .sM0 := fun g => by
      constructor
      · intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; cases h; cases h; cases h
      · intro h; exact Or.inl ⟨rfl, h⟩
    intro hb; apply hNoColl
    exact (badRomDagHash_congr (fun _ => Iff.rfl) hsm0).mp hb
  have hAuthPack := A.authRow_pack_eq_target hNoCollA
  have h8k : 8 * (dag.size / 8) = dag.size := by have := hSsa.2.1; omega
  intro gR hgR
  have hFields := sDagAuth_row_fields C hgR
  have hAuth := hAuthPack gR hgR
  have hidxLt : (W gR 0 0).toNat < dag.size := by have := hAuth.1; omega
  let dbLo : Fin 8 → Goldilocks := fun j => W gR 1 ⟨j.val, by omega⟩
  let dbHi : Fin 8 → Goldilocks := fun j => W gR 1 ⟨8 + j.val, by omega⟩
  let pid := Goldilocks.ofNat 8 * W gR 0 3 + W gR 0 5
  have hPackMem : (-(Goldilocks.ofNat 4), tagU64Pack, [pid, lo32 dbLo, hi32 dbLo, lo32 dbHi, hi32 dbHi]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap (whirVerRowBusItems phaseTable W) :=
    List.mem_flatMap.mpr ⟨gR, List.mem_finRange gR, by
        unfold whirVerRowBusItems; dsimp only; rw [hgR]; unfold sDagAuthBusItems
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))⟩
  obtain ⟨_, _, _, _, _, _, _, _, hPackEq⟩ := T.u64Pack_exact (Or.inl hPackMem)
  -- Prove `(W gR 0 3).toNat < 2^(m-4)` via `TAG_ROM_BLK_AUTH` + `d_chain` `B2Init`!
  have hHBlkLt : (W gR 0 3).toNat < 2 ^ (m - 4) := by
    have hcnt := A.romBlkAuth_count_eq (W gR 0 3) (W gR 0 4)
    dsimp only at hcnt
    have haPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 3 = W gR 0 3 ∧ W g 0 4 = W gR 0 4)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gR, decide_eq_true ⟨hgR, rfl, rfl⟩⟩)
    obtain ⟨gC, hgC⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR 0 3 ∧ W g 2 12 = W gR 0 4)).length)
    obtain ⟨hcC, h6C, hhC, _⟩ := of_decide_eq_true (List.mem_filter.mp hgC).2
    have h7C := (dChainResidualsWith_rom_blk_sound (W gC)
      ((C.mode_iff gC).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hcC) (C.hDChainRes gC) h6C).1
    have hIn0 : (-1, tagB2In, [W gC 2 2, Goldilocks.ofNat 0, 0, W gC 0 0, W gC 0 1, W gC 2 0, W gC 2 1]) ∈
        (List.finRange (2 ^ (m - 2))).flatMap (whirVerRowBusItems phaseTable W) :=
      List.mem_flatMap.mpr ⟨gC, List.mem_finRange gC, by
        unfold whirVerRowBusItems; dsimp only; rw [hcC]; unfold dChainBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, ?_⟩)))))
        simp [h7C]⟩
    have hm1_ne0 : (-1 : Goldilocks) ≠ 0 := by decide
    have hm1_neg : -(-1 : Goldilocks) = 1 := by decide
    obtain ⟨itB, _, htagB, hvalsB, gBI, hgBI, hmemBI⟩ :=
      glBus_exists_server_of_const_client T.hwt T.hbal tagB2In (by decide)
        [W gC 2 2, Goldilocks.ofNat 0, 0, W gC 0 0, W gC 0 1, W gC 2 0, W gC 2 1] rfl (-1 : Goldilocks) hm1_ne0
        (fun it => ∃ g : Fin (2 ^ (m - 2)), selBInit (W g) = 1 ∧ it ∈ whirVerRowBusItems phaseTable W g)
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
  have hPidToNat : pid.toNat = 8 * (W gR 0 3).toNat + (W gR 0 5).toNat := by
    have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
    have h5lt : (W gR 0 5).toNat < 8 := hFields.2.1
    have heq : pid = Goldilocks.ofNat (8 * (W gR 0 3).toNat + (W gR 0 5).toNat) := toZMod_injective (by
      dsimp only [pid]
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat,
          gl_toZMod_eq_natCast_toNat (W gR 0 3), gl_toZMod_eq_natCast_toNat (W gR 0 5)]
      push_cast; ring)
    rw [heq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  change packTableOfTrace W (fun g => A.b2.isSM g 0) pid.toNat = _ at hPackEq
  rw [hPidToNat, hAuth.2.2.2] at hPackEq
  have hbLt := hFields.2.2.2.2.2.2
  have hLoToNat : ∀ (u : Fin 8 → Goldilocks), (∀ j, (u j).toNat < 256) →
      (lo32 u).toNat = lo32Nat (fun j => (u j).toNat) ∧
      (hi32 u).toNat = hi32Nat (fun j => (u j).toNat) := fun u hu => by
    have hl := toZMod_lo32 u (fun j => (u j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val])
    have hh := toZMod_hi32 u (fun j => (u j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val])
    have heql : lo32 u = Goldilocks.ofNat (lo32Nat fun j => (u j).toNat) := toZMod_injective (by rw [hl, toZMod_ofNat])
    have heqh : hi32 u = Goldilocks.ofNat (hi32Nat fun j => (u j).toNat) := toZMod_injective (by rw [hh, toZMod_ofNat])
    exact ⟨by rw [heql, gl_ofNat_toNat_eq_of_lt (by have := lo32Nat_lt _ hu; unfold Goldilocks.order; omega)],
           by rw [heqh, gl_ofNat_toNat_eq_of_lt (by have := hi32Nat_lt _ hu; unfold Goldilocks.order; omega)]⟩
  have h0L := hLoToNat dbLo (fun j => hbLt ⟨j.val, by omega⟩)
  have h1L := hLoToNat dbHi (fun j => hbLt ⟨8 + j.val, by omega⟩)
  have hw0B : u64OfBytes (fun j : Fin 8 => (W gR 1 ⟨j.val, by omega⟩).toNat) =
      LittleEndian.word64 (encodeDagBytes dag) (16 * (W gR 0 0).toNat) := by
    have := congrArg Prod.fst hPackEq
    rw [h0L.1, h0L.2, u64OfHalves_eq_u64OfBytes (fun j => hbLt ⟨j.val, by omega⟩)] at this
    exact this.symm
  have hw1B : u64OfBytes (fun j : Fin 8 => (W gR 1 ⟨8 + j.val, by omega⟩).toNat) =
      LittleEndian.word64 (encodeDagBytes dag) (16 * (W gR 0 0).toNat + 8) := by
    have := congrArg Prod.snd hPackEq
    rw [h1L.1, h1L.2, u64OfHalves_eq_u64OfBytes (fun j => hbLt ⟨8 + j.val, by omega⟩)] at this
    exact this.symm
  have hBytes := encodeDagBytes_bytes_of_words dag hidxLt (b := fun k : Fin 16 => (W gR 1 ⟨k.val, by omega⟩).toNat)
    hbLt hw0B hw1B
  have hPair : ∀ (i : ℕ) (hi : i + 1 < 16) (v : ℕ), v < 65536 →
      (W gR 1 ⟨i, by omega⟩).toNat = v % 256 →
      (W gR 1 ⟨i + 1, by omega⟩).toNat = (v / 256) % 256 →
      W gR 1 ⟨i, by omega⟩ + Goldilocks.ofNat 256 * W gR 1 ⟨i + 1, by omega⟩ = Goldilocks.ofNat v := by
    intro i hi v hv hlo hhi
    have hdiv : (v / 256) % 256 = v / 256 := Nat.mod_eq_of_lt (by omega)
    rw [hdiv] at hhi
    apply toZMod_injective
    rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat,
        gl_toZMod_eq_natCast_toNat (W gR 1 ⟨i, by omega⟩),
        gl_toZMod_eq_natCast_toNat (W gR 1 ⟨i + 1, by omega⟩), hlo, hhi]
    have : (v % 256) + 256 * (v / 256) = v := by omega
    have hcast : (((v % 256) + 256 * (v / 256) : ℕ) : GoldilocksField) = (v : GoldilocksField) := by rw [this]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
  refine ⟨hidxLt, ?_⟩
  have hSsaI := hSsa.2.2.2.1 (W gR 0 0).toNat hidxLt
  cases hEnt : dag[(W gR 0 0).toNat]'hidxLt with
  | const reg val =>
    rw [hEnt] at hSsaI
    have hSpecC := encodeDagEntry16B_const_spec reg val
    have hb15 : (W gR 1 15).toNat = 255 := by
      have h := hBytes ⟨15, by decide⟩; change (W gR 1 15).toNat = _ at h
      rw [hEnt] at h; exact h.trans hSpecC.2.2.2
    have hIsC1 : W gR 0 9 = 1 := by
      rcases hFields.2.2.2.1 with h0 | h1
      · have := (hFields.2.2.2.2.1 h0).2; omega
      · exact h1
    have hb8 := hBytes ⟨8, by decide⟩; have hb9 := hBytes ⟨9, by decide⟩
    dsimp only at hb8 hb9; rw [hEnt] at hb8 hb9
    have hRegEq := hPair 8 (by decide) reg (by unfold dagInvSentinel at hSsaI; omega)
      (hb8.trans hSpecC.2.1) (hb9.trans hSpecC.2.2.1)
    -- Decode `val`: `word64 (encodeDagEntry16B (.const reg val)) 0 = val.toNat.toUInt64`!
    have hValW : u64OfBytes (fun j : Fin 8 => (W gR 1 ⟨j.val, by omega⟩).toNat) = val.toNat.toUInt64 := by
      have hfun : (fun j : Fin 8 => (W gR 1 ⟨j.val, by omega⟩).toNat) =
          (fun j : Fin 8 => (LittleEndian.byteOrZero (encodeDagEntry16B (.const reg val)) (0 + j.val)).toNat) := by
        funext j
        have hj := hBytes ⟨j.val, by omega⟩; dsimp only at hj
        rw [hEnt] at hj; rw [Nat.zero_add]; exact hj
      rw [hfun, ← word64_eq_u64OfBytes]
      exact hSpecC.1
    have hValNat := congrArg UInt64.toNat hValW
    rw [← u64OfHalves_eq_u64OfBytes (fun j => hbLt ⟨j.val, by omega⟩),
        u64OfHalves_toNat _ _ (lo32Nat_lt _ (fun j => hbLt ⟨j.val, by omega⟩))
          (hi32Nat_lt _ (fun j => hbLt ⟨j.val, by omega⟩)),
        UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by have := Goldilocks.toNat_lt_order val; unfold Goldilocks.order at *; omega)] at hValNat
    have hValEq : lo32 dbLo + Goldilocks.ofNat (2 ^ 32) * hi32 dbLo = val := by
      apply toZMod_injective
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat,
          gl_toZMod_eq_natCast_toNat (lo32 dbLo), gl_toZMod_eq_natCast_toNat (hi32 dbLo),
          gl_toZMod_eq_natCast_toNat val, h0L.1, h0L.2]
      have hcast : ((lo32Nat (fun j => (dbLo j).toNat) + 2 ^ 32 * hi32Nat (fun j => (dbLo j).toNat) : ℕ) : GoldilocksField) =
          (val.toNat : GoldilocksField) := by rw [hValNat]
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    exact ⟨hIsC1, hRegEq, hValEq⟩
  | ops g0 g1 =>
    rw [hEnt] at hSsaI
    have hSpecO := encodeDagEntry16B_ops_bytes g0 g1
    have hb15 : (W gR 1 15).toNat = (g1.to_ / 256) % 256 := by
      have h := hBytes ⟨15, by decide⟩; change (W gR 1 15).toNat = _ at h
      rw [hEnt] at h; exact h.trans hSpecO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hIsC0 : W gR 0 9 = 0 := by
      rcases hFields.2.2.2.1 with h0 | h1
      · exact h0
      · have hb15Eq := (hFields.2.2.2.2.2.1 h1).1
        rw [hb15Eq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; decide)] at hb15
        omega
    have hMultC0 := (hFields.2.2.2.2.1 hIsC0).1
    have hB : ∀ k : Fin 16, (W gR 1 ⟨k.val, by omega⟩).toNat =
        (LittleEndian.byteOrZero (encodeDagEntry16B (.ops g0 g1)) k.val).toNat := fun k => by
      have hk := hBytes k; rwa [hEnt] at hk
    refine ⟨hIsC0, hMultC0,
      hPair 0 (by decide) g0.ta hSsaI.1 ((hB 0).trans hSpecO.1) ((hB 1).trans hSpecO.2.1),
      hPair 2 (by decide) g0.tb hSsaI.2.1 ((hB 2).trans hSpecO.2.2.1) ((hB 3).trans hSpecO.2.2.2.1),
      hPair 4 (by decide) g0.td hSsaI.2.2.1 ((hB 4).trans hSpecO.2.2.2.2.1) ((hB 5).trans hSpecO.2.2.2.2.2.1),
      hPair 6 (by decide) g0.to_ (by unfold dagInvSentinel at hSsaI; omega) ((hB 6).trans hSpecO.2.2.2.2.2.2.1) ((hB 7).trans hSpecO.2.2.2.2.2.2.2.1),
      hPair 8 (by decide) g1.ta hSsaI.2.2.2.2.1 ((hB 8).trans hSpecO.2.2.2.2.2.2.2.2.1) ((hB 9).trans hSpecO.2.2.2.2.2.2.2.2.2.1),
      hPair 10 (by decide) g1.tb hSsaI.2.2.2.2.2.1 ((hB 10).trans hSpecO.2.2.2.2.2.2.2.2.2.2.1) ((hB 11).trans hSpecO.2.2.2.2.2.2.2.2.2.2.2.1),
      hPair 12 (by decide) g1.td hSsaI.2.2.2.2.2.2.1 ((hB 12).trans hSpecO.2.2.2.2.2.2.2.2.2.2.2.2.1) ((hB 13).trans hSpecO.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      hPair 14 (by decide) g1.to_ (by omega) ((hB 14).trans hSpecO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((hB 15).trans hSpecO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩

/-- **Master `WhirVerAir` `DagSatisfied` + `WhirVerChRpc.{rpc0, rpc11, rpc12}` Extraction Theorem:**
Even with completely unconstrained `Goldilocks` output multiplicities `outMult` (`s_E`),
`multC` (`s_DagAuth`), and `p2` (`OP_CH_DAG_PUSH`), under `DagEntriesSsa dag`,
`WhirVerDagPushOk W dag`, and `¬ BadWhirVerDagHash W dag`:
1. `DagSatisfied dag (dagRegsOfTrace W dag)` holds verbatim!
2. Every `s_FsmCh` row satisfies `WhirVerChRpc.rpc0`, `rpc11`, and `rpc12` for
   `(hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?, dagRegsOfTrace W dag)`! -/
theorem WhirVerAirBusCtx.dag_and_ext5_sound {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {cfg : WhirVerConfig}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (dag : Array DagEntry)
    (hSsa : DagEntriesSsa dag)
    (hPushOk : WhirVerDagPushOk W dag)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hNoColl : ¬ BadWhirVerDagHash W dag) :
    let dagRegs := dagRegsOfTrace W dag
    DagSatisfied dag dagRegs ∧
    (∀ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .sFsmCh →
      (fsmChOh (W g) ⟨0, by decide⟩ = 1 →
        hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk? (W g 1 18 + W g 1 4).toNat =
          some (W g 0 0, W g 0 1, W g 0 2, W g 0 3)) ∧
      (fsmChOh (W g) ⟨11, by decide⟩ = 1 →
        dagRegs (W g 1 18 + W g 1 4).toNat = ⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩) ∧
      (fsmChOh (W g) ⟨12, by decide⟩ = 1 →
        dagRegs (W g 1 18 + W g 1 4).toNat = ⟨W g 0 0, W g 0 1, W g 0 2, W g 0 3, W g 0 4⟩)) := by
  classical
  let A := C.toSharedAuth dag hSsa hCfgLen hCfgDig
  let T := C.toSharedBlake2b
  let dagRegs := dagRegsOfTrace W dag
  have hPubClient := (A.dPub_unique_and_client_pubIo_sound).2
  have h8k : 8 * (dag.size / 8) = dag.size := by have := hSsa.2.1; omega
  have hDagRowDecoded := whirVer_sDagAuth_row_decoded C dag hSsa hCfgLen hCfgDig hNoColl
  -- Step B: Exact `TAG_DAG_OP` balance (`±1/0` everywhere!):
  -- 1. Every active `s_E` bank `(g, k)` matches a `.ops` gate in `dag`!
  -- 2. Every `.ops` gate in `dag` is executed by a UNIQUE active `s_E` bank `(g, k)`!
  have hInvMBool : ∀ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .sE →
      ext5InvMode (W g) = 0 ∨ ext5InvMode (W g) = 1 := fun g hg => by
    have hsE : selE (W g) = 1 := (C.mode_iff g).2.2.2.2.2.2.1.mpr hg
    have hr : selE (W g) * ext5InvMode (W g) * (ext5InvMode (W g) - 1) = Goldilocks.zero :=
      C.hExt5DagRes g _ (by
        unfold ext5DagResiduals
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsE (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  let gateTuple (gate : DagGate) : List Goldilocks :=
    [Goldilocks.ofNat gate.ta, Goldilocks.ofNat gate.tb, Goldilocks.ofNat gate.td, Goldilocks.ofNat gate.to_]
  let bankOpTuple (g : Fin (2 ^ (m - 2))) (k : Fin 3) : List Goldilocks :=
    let invM := ext5InvMode (W g)
    let norm := (1 : Goldilocks) - invM
    match k.val with
    | 0 => [W g 3 3, norm * W g 3 6, norm * W g 3 9 + invM * Goldilocks.ofNat dagInvSentinel, W g 3 12]
    | 1 => [W g 3 4, W g 3 7, W g 3 10, W g 3 13]
    | _ => [W g 3 5, W g 3 8, W g 3 11, W g 3 14]
  let bankActive (g : Fin (2 ^ (m - 2))) (k : Fin 3) : Prop :=
    whirVerRowModeOf (W g) = .sE ∧ (k.val = 0 ∨ ext5InvMode (W g) = 0)
  have hDagOpCount : ∀ tup : List Goldilocks, tup.length = 4 →
      (((List.finRange (2 ^ (m - 2))).flatMap fun g =>
          (List.finRange 3).filter fun k => decide (bankActive g k ∧ bankOpTuple g k = tup)).length : ℤ) =
      (((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
             W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup)).length : ℤ) +
      (((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
             W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup)).length : ℤ) := by
    intro tup htupLen
    have hunit : ∀ it ∈ ((List.finRange (2 ^ (m - 2))).flatMap (whirVerRowBusItems phaseTable W) ++
          negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)),
        it.2.1 = tagDagOp → it.2.2 = tup → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
      intro it hit htag _
      rcases List.mem_append.mp hit with htr | hpub
      · rcases List.mem_flatMap.mp htr with ⟨g, _, hm⟩
        unfold whirVerRowBusItems at hm; dsimp only at hm
        cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hm
        · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hm)
        · unfold ext5DagBusItems at hm
          rcases List.mem_append.mp hm with hL | hR
          · rcases List.mem_append.mp hL with hLL | hLR
            · rcases List.mem_append.mp hLL with hLLL | hLLR
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hLLL
                rcases hLLL with rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hLLR
                rcases hLLR with rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hLR
              rcases hLR with rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
            rcases hR with rfl | rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · rcases hInvMBool g hmd with h0 | h1
              · exact Or.inr (Or.inl (by dsimp only; rw [h0]; decide))
              · exact Or.inl (by dsimp only; rw [h1]; decide)
            · rcases hInvMBool g hmd with h0 | h1
              · exact Or.inr (Or.inl (by dsimp only; rw [h0]; decide))
              · exact Or.inl (by dsimp only; rw [h1]; decide)
        · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hm)
        · unfold sDagAuthBusItems at hm
          rcases List.mem_append.mp hm with hL | hR
          · rcases List.mem_flatMap.mp hL with ⟨_, _, hx⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
            rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals try (dsimp only at htag; exact absurd htag (by decide))
            all_goals
              rcases (sDagAuth_row_fields C hmd).2.2.2.1 with h0 | h1
              · exact Or.inr (Or.inr (by dsimp only; rw [h0]; decide))
              · exact Or.inl (by dsimp only; rw [h1]; decide)
        · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hm)
      · rcases C.pubItems_tag hpub with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide)
    have h0 := glBus_netFlowInt_eq_zero T.hwt T.hbal T.bus_length_lt tagDagOp (by decide) tup htupLen hunit
    rw [glNetFlowInt_append] at h0
    have hpub0 : glNetFlowInt (negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
        tagDagOp tup = 0 := by
      rw [glNetFlowInt_filter_tag]
      have hempty : (negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)).filter
          (fun it => decide (it.2.1 = tagDagOp)) = [] := by
        rw [List.filter_eq_nil_iff]; intro it hit; simp only [decide_eq_true_eq]
        rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
      rw [hempty]; rfl
    rw [hpub0, add_zero, glNetFlowInt_flatMap] at h0
    have hrow : ∀ g : Fin (2 ^ (m - 2)),
        glNetFlowInt (whirVerRowBusItems phaseTable W g) tagDagOp tup =
        (((List.finRange 3).filter fun k => decide (bankActive g k ∧ bankOpTuple g k = tup)).length : ℤ) -
        (if whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
             W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup then 1 else 0) -
        (if whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
             W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup then 1 else 0) := fun g => by
      rw [glNetFlowInt_filter_tag]
      have hfilt_other : ∀ {l : List GlBusItem}, (∀ it ∈ l, it.2.1 ≠ tagDagOp) →
          l.filter (fun it => decide (it.2.1 = tagDagOp)) = [] := fun h =>
        List.filter_eq_nil_iff.mpr fun it hit => by simp [h it hit]
      unfold whirVerRowBusItems; dsimp only
      suffices hM : ∀ md : WhirVerRowMode, whirVerRowModeOf (W g) = md →
          glNetFlowInt
            ((match md with
              | .sG => gCallBusItems (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g)
              | .sBInit => b2InitBusItems (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g)
              | .sBFin => b2FinBusItems (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g)
              | .sE => ext5DagBusItems (W g)
              | .sLut => whirVerTableBusItems g.val (xHiOfBool (bitsOfNat (m - 2) g.val)) phaseTable (W g)
              | .sFsmMathA => fsmMathABusItems (W g)
              | .sFsmMerkle => fsmMerkleBusItems (W g)
              | .sFsmMathB => fsmMathBBusItems (W g)
              | .sFsmCh => fsmChBusItems (W g)
              | .sDagAuth => sDagAuthBusItems (W g)
              | .sMem => sMemBusItems (W g)
              | .sM0 => msgScheduleBusItems ⟨0, by decide⟩ (W g)
              | .sM1 => msgScheduleBusItems ⟨1, by decide⟩ (W g)
              | .sM2 => msgScheduleBusItems ⟨2, by decide⟩ (W g)
              | .sM3 => msgScheduleBusItems ⟨3, by decide⟩ (W g)
              | .dMerkle => whirVerDMerkleBusItems (W g)
              | .dPack => dPackBusItems (W g)
              | .dChain => dChainBusItems (W g)
              | .dPub => dPubBusItems (W g)).filter fun it => decide (it.2.1 = tagDagOp)) tagDagOp tup =
          (((List.finRange 3).filter fun k => decide (bankActive g k ∧ bankOpTuple g k = tup)).length : ℤ) -
          (if whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
              [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
               W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup then 1 else 0) -
          (if whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
              [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
               W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup then 1 else 0) by
        exact hM (whirVerRowModeOf (W g)) rfl
      intro md hmd
      cases md
      · rw [hfilt_other (fun it hi => glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · -- `sE`
        have hF : (ext5DagBusItems (W g)).filter (fun it => decide (it.2.1 = tagDagOp)) =
            [(1, tagDagOp, bankOpTuple g ⟨0, by decide⟩),
             ((1 : Goldilocks) - ext5InvMode (W g), tagDagOp, bankOpTuple g ⟨1, by decide⟩),
             ((1 : Goldilocks) - ext5InvMode (W g), tagDagOp, bankOpTuple g ⟨2, by decide⟩)] := by
          unfold ext5DagBusItems
          simp only [List.filter_append, List.filter_cons, List.filter_nil,
            tagExt5Bus, tagDagOp, decide_true, ↓reduceIte]
          rfl
        rw [hF]
        simp only [hmd, reduceCtorEq, false_and, ↓reduceIte, sub_zero]
        unfold glNetFlowInt
        rcases hInvMBool g hmd with h0 | h1
        · have hnorm : (1 : Goldilocks) - ext5InvMode (W g) = 1 := by rw [h0]; decide
          rw [hnorm]
          simp only [List.finRange_succ, List.finRange_zero, List.filter_cons, List.filter_nil,
            bankActive, hmd, h0, true_and, or_true, List.map_cons, List.map_nil]
          by_cases c0 : bankOpTuple g 0 = tup <;> by_cases c1 : bankOpTuple g 1 = tup <;>
            by_cases c2 : bankOpTuple g 2 = tup <;> simp [c0, c1, c2, glSignInt_one]
        · have hnorm : (1 : Goldilocks) - ext5InvMode (W g) = 0 := by rw [h1]; decide
          have hne0 : ext5InvMode (W g) ≠ 0 := by rw [h1]; decide
          rw [hnorm]
          simp only [List.finRange_succ, List.finRange_zero, List.filter_cons, List.filter_nil,
            bankActive, hmd, hne0, true_and, or_false, List.map_cons, List.map_nil]
          by_cases c0 : bankOpTuple g 0 = tup <;> by_cases c1 : bankOpTuple g 1 = tup <;>
            by_cases c2 : bankOpTuple g 2 = tup <;> simp [c0, c1, c2, glSignInt_one, glSignInt_zero]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · -- `sDagAuth`
        have hF : (sDagAuthBusItems (W g)).filter (fun it => decide (it.2.1 = tagDagOp)) =
            [(-((1 : Goldilocks) - W g 0 9), tagDagOp,
               [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
                W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7]),
             (-((1 : Goldilocks) - W g 0 9), tagDagOp,
               [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
                W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15])] := by
          unfold sDagAuthBusItems
          rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun it hit => by
            rcases List.mem_flatMap.mp hit with ⟨_, _, hm⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> simp [tagXor, tagDagOp]), List.nil_append]
          simp [tagXor, tagRomChain, tagRomBlkAuth, tagU64Pack, tagDagOp, tagExt5Bus]
        rw [hF]
        simp only [bankActive, hmd, reduceCtorEq, false_and, decide_false,
          List.finRange_succ, List.finRange_zero, List.filter_cons,
          Bool.false_eq_true, ↓reduceIte, true_and]
        unfold glNetFlowInt
        rcases (sDagAuth_row_fields C hmd).2.2.2.1 with h0 | h1
        · have hm1 : -((1 : Goldilocks) - W g 0 9) = -1 := by rw [h0]; decide
          rw [hm1]
          by_cases c0 : [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
              W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup <;>
            by_cases c1 : [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
              W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup <;>
            simp [h0, c0, c1, glSignInt_neg_one]
        · have h0' : -((1 : Goldilocks) - W g 0 9) = 0 := by rw [h1]; decide
          have hne0 : W g 0 9 ≠ 0 := by rw [h1]; decide
          rw [h0']
          by_cases c0 : [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
              W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup <;>
            by_cases c1 : [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
              W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup <;>
            simp [hne0, c0, c1, glSignInt_zero]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (sMemBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (dPackBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (dChainBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (dPubBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
    have hsum : ∀ l : List (Fin (2 ^ (m - 2))),
        (l.map fun g => glNetFlowInt (whirVerRowBusItems phaseTable W g) tagDagOp tup).sum =
        ((l.flatMap fun g => (List.finRange 3).filter fun k => decide (bankActive g k ∧ bankOpTuple g k = tup)).length : ℤ) -
        ((l.filter fun g => decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
             W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup)).length : ℤ) -
        ((l.filter fun g => decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
             W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup)).length : ℤ) := by
      intro l; induction l with
      | nil => simp
      | cons g tl ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
          List.filter_cons, hrow g, ih]
        by_cases c1 : whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
             W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup <;>
          by_cases c2 : whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
             W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup
        · rw [ite_eq_left_of_eq_true _ _ (eq_true c1), ite_eq_left_of_eq_true _ _ (eq_true c2),
              decide_eq_true c1, decide_eq_true c2]
          simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]; omega
        · rw [ite_eq_left_of_eq_true _ _ (eq_true c1), ite_eq_right_of_eq_false _ _ (eq_false c2),
              decide_eq_true c1, decide_eq_false c2]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one]; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_left_of_eq_true _ _ (eq_true c2),
              decide_eq_false c1, decide_eq_true c2]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one]; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_right_of_eq_false _ _ (eq_false c2),
              decide_eq_false c1, decide_eq_false c2]
          simp only [↓reduceIte, Bool.false_eq_true]; omega
    rw [hsum (List.finRange (2 ^ (m - 2)))] at h0
    omega
  -- Helper: from `hDagOpCount`, every active `s_E` bank `(g, k)` corresponds to a `.ops` gate in `dag`,
  -- and any two active `s_E` banks writing to the same register `to_` MUST be equal (`g = g' ∧ k = k'`)!
  have hBankMatchesDag : ∀ (g : Fin (2 ^ (m - 2))) (k : Fin 3), bankActive g k →
      ∃ (i : ℕ) (hi : i < dag.size) (g0 g1 : DagGate), dag[i]'hi = .ops g0 g1 ∧
        (bankOpTuple g k = gateTuple g0 ∨ bankOpTuple g k = gateTuple g1) := by
    intro g k hact
    have hlen4 : (bankOpTuple g k).length = 4 := by
      unfold bankOpTuple; fin_cases k <;> rfl
    have hcnt := hDagOpCount (bankOpTuple g k) hlen4
    have hposL : 0 < ((List.finRange (2 ^ (m - 2))).flatMap fun g' =>
        (List.finRange 3).filter fun k' => decide (bankActive g' k' ∧ bankOpTuple g' k' = bankOpTuple g k)).length :=
      List.length_pos_of_mem (List.mem_flatMap.mpr ⟨g, List.mem_finRange g,
        List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true ⟨hact, rfl⟩⟩⟩)
    have hposR : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g' =>
        decide (whirVerRowModeOf (W g') = .sDagAuth ∧ W g' 0 9 = 0 ∧
          [W g' 1 0 + Goldilocks.ofNat 256 * W g' 1 1, W g' 1 2 + Goldilocks.ofNat 256 * W g' 1 3,
           W g' 1 4 + Goldilocks.ofNat 256 * W g' 1 5, W g' 1 6 + Goldilocks.ofNat 256 * W g' 1 7] = bankOpTuple g k)).length ∨
      0 < ((List.finRange (2 ^ (m - 2))).filter fun g' =>
        decide (whirVerRowModeOf (W g') = .sDagAuth ∧ W g' 0 9 = 0 ∧
          [W g' 1 8 + Goldilocks.ofNat 256 * W g' 1 9, W g' 1 10 + Goldilocks.ofNat 256 * W g' 1 11,
           W g' 1 12 + Goldilocks.ofNat 256 * W g' 1 13, W g' 1 14 + Goldilocks.ofNat 256 * W g' 1 15] = bankOpTuple g k)).length := by
      omega
    rcases hposR with hL | hR
    · obtain ⟨gR, hgR⟩ := List.length_pos_iff_exists_mem.mp hL
      obtain ⟨hmdR, h90, htup⟩ := of_decide_eq_true (List.mem_filter.mp hgR).2
      obtain ⟨hi, hDec⟩ := hDagRowDecoded gR hmdR
      cases hEnt : dag[(W gR 0 0).toNat]'hi with
      | const reg val => rw [hEnt] at hDec; rw [hDec.1] at h90; exact absurd h90 (by decide)
      | ops g0 g1 =>
        rw [hEnt] at hDec
        refine ⟨(W gR 0 0).toNat, hi, g0, g1, hEnt, Or.inl ?_⟩
        rw [← htup, hDec.2.2.1, hDec.2.2.2.1, hDec.2.2.2.2.1, hDec.2.2.2.2.2.1]
    · obtain ⟨gR, hgR⟩ := List.length_pos_iff_exists_mem.mp hR
      obtain ⟨hmdR, h90, htup⟩ := of_decide_eq_true (List.mem_filter.mp hgR).2
      obtain ⟨hi, hDec⟩ := hDagRowDecoded gR hmdR
      cases hEnt : dag[(W gR 0 0).toNat]'hi with
      | const reg val => rw [hEnt] at hDec; rw [hDec.1] at h90; exact absurd h90 (by decide)
      | ops g0 g1 =>
        rw [hEnt] at hDec
        refine ⟨(W gR 0 0).toNat, hi, g0, g1, hEnt, Or.inr ?_⟩
        rw [← htup, hDec.2.2.2.2.2.2.1, hDec.2.2.2.2.2.2.2.1, hDec.2.2.2.2.2.2.2.2.1, hDec.2.2.2.2.2.2.2.2.2]
  have hBankOutEq : ∀ (g : Fin (2 ^ (m - 2))) (k : Fin 3),
      (bankOpTuple g k)[3]? = some (W g 3 ⟨12 + k.val, by omega⟩) := fun g k => by
    unfold bankOpTuple; fin_cases k <;> rfl
  -- For EVERY `.ops` gate `gate` at entry `i`, there is a UNIQUE active `s_E` bank `(g, k)` with `bankOpTuple g k = gateTuple gate`!
  have hDagGateUniqueBank : ∀ (i : ℕ) (hi : i < dag.size) (g0 g1 : DagGate), dag[i]'hi = .ops g0 g1 →
      ∀ (gate : DagGate), (gate = g0 ∨ gate = g1) →
        ∃ (g : Fin (2 ^ (m - 2))) (k : Fin 3), bankActive g k ∧ bankOpTuple g k = gateTuple gate ∧
          ∀ g' k', bankActive g' k' → bankOpTuple g' k' = gateTuple gate → g' = g ∧ k' = k := by
    intro i hi g0 g1 hEnt gate hgate
    -- Count of matching `s_DagAuth` slots at `gateTuple gate` is EXACTLY `1`!
    have hAuthI := A.authRow_unique_per_idx i
    have hiLt : i < 8 * (dag.size / 8) := by omega
    simp only [hiLt, ↓reduceIte] at hAuthI
    obtain ⟨gR0, hgR0⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ (W g 0 0).toNat = i)).length)
    obtain ⟨hmdR0, hidxR0⟩ := of_decide_eq_true (List.mem_filter.mp hgR0).2
    -- Any `s_DagAuth` row `gR` emitting `gateTuple gate` in slot 0 or 1 MUST have `gR = gR0` AND exact slot!
    have hGateToLt : gate.to_ < Goldilocks.order := by
      have hS := hSsa.2.2.2.1 i hi; rw [hEnt] at hS
      unfold dagInvSentinel Goldilocks.order at *; rcases hgate with rfl | rfl <;> omega
    have hOnlyR0 : ∀ gR : Fin (2 ^ (m - 2)), whirVerRowModeOf (W gR) = .sDagAuth → W gR 0 9 = 0 →
        (([W gR 1 0 + Goldilocks.ofNat 256 * W gR 1 1, W gR 1 2 + Goldilocks.ofNat 256 * W gR 1 3,
           W gR 1 4 + Goldilocks.ofNat 256 * W gR 1 5, W gR 1 6 + Goldilocks.ofNat 256 * W gR 1 7] = gateTuple gate →
            gR = gR0 ∧ gate = g0) ∧
         ([W gR 1 8 + Goldilocks.ofNat 256 * W gR 1 9, W gR 1 10 + Goldilocks.ofNat 256 * W gR 1 11,
           W gR 1 12 + Goldilocks.ofNat 256 * W gR 1 13, W gR 1 14 + Goldilocks.ofNat 256 * W gR 1 15] = gateTuple gate →
            gR = gR0 ∧ gate = g1)) := by
      intro gR hmdR h90
      obtain ⟨hj, hDec⟩ := hDagRowDecoded gR hmdR
      cases hEntJ : dag[(W gR 0 0).toNat]'hj with
      | const reg val => rw [hEntJ] at hDec; rw [hDec.1] at h90; exact absurd h90 (by decide)
      | ops a0 a1 =>
        rw [hEntJ] at hDec
        have hSsaJ := hSsa.2.2.2.1 (W gR 0 0).toNat hj; rw [hEntJ] at hSsaJ
        have hSsaIJ := hSsa.2.2.2.2 i hi (W gR 0 0).toNat hj; rw [hEnt, hEntJ] at hSsaIJ
        have hSsaI := hSsa.2.2.2.1 i hi; rw [hEnt] at hSsaI
        have hUniqGR : (W gR 0 0).toNat = i → gR = gR0 := fun heq => by
          rcases List.length_eq_one_iff.mp hAuthI with ⟨x, hx⟩
          have hm1 : gR ∈ (List.finRange (2 ^ (m - 2))).filter fun g => decide (A.isAuthRow g ∧ (W g 0 0).toNat = i) :=
            List.mem_filter.mpr ⟨List.mem_finRange gR, decide_eq_true ⟨hmdR, heq⟩⟩
          have hm2 : gR0 ∈ (List.finRange (2 ^ (m - 2))).filter fun g => decide (A.isAuthRow g ∧ (W g 0 0).toNat = i) :=
            List.mem_filter.mpr ⟨List.mem_finRange gR0, decide_eq_true ⟨hmdR0, hidxR0⟩⟩
          rw [hx, List.mem_singleton] at hm1 hm2; exact hm1.trans hm2.symm
        constructor
        · intro heq
          have hto := congrArg (fun l => l[3]?) heq
          simp only [gateTuple, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hto
          rw [hDec.2.2.2.2.2.1] at hto
          have htoNat := gl_ofNat_inj_of_lt (by unfold dagInvSentinel Goldilocks.order at *; omega) hGateToLt hto
          have hij : (W gR 0 0).toNat = i := by
            by_contra hne; have hd := hSsaIJ (Ne.symm hne)
            rcases hgate with rfl | rfl <;> omega
          have hgrEq := hUniqGR hij
          have ha0Eq : a0 = g0 := by
            have h1 : dag[(W gR 0 0).toNat]'hj = dag[i]'hi := by congr 1
            rw [hEntJ, hEnt] at h1; exact (DagEntry.ops.inj h1).1
          have hgEq : gate = g0 := by
            rcases hgate with rfl | rfl; rfl; exfalso; rw [ha0Eq] at htoNat; exact hSsaI.2.2.2.2.2.2.2.2 htoNat
          exact ⟨hgrEq, hgEq⟩
        · intro heq
          have hto := congrArg (fun l => l[3]?) heq
          simp only [gateTuple, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hto
          rw [hDec.2.2.2.2.2.2.2.2.2] at hto
          have htoNat := gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) hGateToLt hto
          have hij : (W gR 0 0).toNat = i := by
            by_contra hne; have hd := hSsaIJ (Ne.symm hne)
            rcases hgate with rfl | rfl <;> omega
          have hgrEq := hUniqGR hij
          have ha1Eq : a1 = g1 := by
            have h1 : dag[(W gR 0 0).toNat]'hj = dag[i]'hi := by congr 1
            rw [hEntJ, hEnt] at h1; exact (DagEntry.ops.inj h1).2
          have hgEq : gate = g1 := by
            rcases hgate with rfl | rfl; exfalso; rw [ha1Eq] at htoNat; exact hSsaI.2.2.2.2.2.2.2.2 htoNat.symm; rfl
          exact ⟨hgrEq, hgEq⟩
    have hcnt := hDagOpCount (gateTuple gate) rfl
    have hDec0 := hDagRowDecoded gR0 hmdR0
    obtain ⟨hi0, hD0⟩ := hDec0
    have hEnt0 : dag[(W gR0 0 0).toNat]'hi0 = .ops g0 g1 := by
      have : dag[(W gR0 0 0).toNat]'hi0 = dag[i]'hi := by congr 1
      exact this.trans hEnt
    rw [hEnt0] at hD0
    have hSsaI := hSsa.2.2.2.1 i hi; rw [hEnt] at hSsaI
    have hne01 : g0 ≠ g1 := fun h => hSsaI.2.2.2.2.2.2.2.2 (congrArg DagGate.to_ h)
    have hRhs1 : (((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
             W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = gateTuple gate)).length : ℤ) +
        (((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
             W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = gateTuple gate)).length : ℤ) = 1 := by
      have hsub1 : ∀ (P : Fin (2 ^ (m - 2)) → Prop) [DecidablePred P],
          (∀ g, P g → g = gR0) → P gR0 →
          ((List.finRange (2 ^ (m - 2))).filter fun g => decide (P g)).length = 1 := by
        intro P _ huniq hP0
        have heq : (List.finRange (2 ^ (m - 2))).filter (fun g => decide (P g)) = [gR0] := by
          have hnd : ((List.finRange (2 ^ (m - 2))).filter fun g => decide (P g)).Nodup :=
            (List.nodup_finRange _).filter _
          have hmem : gR0 ∈ (List.finRange (2 ^ (m - 2))).filter fun g => decide (P g) :=
            List.mem_filter.mpr ⟨List.mem_finRange gR0, decide_eq_true hP0⟩
          have hall : ∀ x ∈ (List.finRange (2 ^ (m - 2))).filter fun g => decide (P g), x = gR0 :=
            fun x hx => huniq x (of_decide_eq_true (List.mem_filter.mp hx).2)
          cases hL : (List.finRange (2 ^ (m - 2))).filter (fun g => decide (P g)) with
          | nil => rw [hL] at hmem; cases hmem
          | cons a tl =>
            rw [hL] at hnd hall
            have ha := hall a List.mem_cons_self; subst ha
            cases tl with
            | nil => rfl
            | cons b tl' =>
              have hb := hall b (List.mem_cons_of_mem _ List.mem_cons_self); subst hb
              exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1
        rw [heq]; rfl
      have hsub0 : ∀ (P : Fin (2 ^ (m - 2)) → Prop) [DecidablePred P], (∀ g, ¬ P g) →
          ((List.finRange (2 ^ (m - 2))).filter fun g => decide (P g)).length = 0 := by
        intro P _ hno
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro g _; simp [hno g]
      rcases hgate with hge | hge
      · rw [hge] at hOnlyR0 ⊢
        have h1 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
              [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
               W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = gateTuple g0)).length = 1 :=
          hsub1 _ (fun g h => ((hOnlyR0 g h.1 h.2.1).1 h.2.2).1)
            ⟨hmdR0, hD0.1, by simp only [gateTuple, hD0.2.2.1, hD0.2.2.2.1, hD0.2.2.2.2.1, hD0.2.2.2.2.2.1]⟩
        have h0 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
              [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
               W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = gateTuple g0)).length = 0 :=
          hsub0 _ (fun g h => hne01 ((hOnlyR0 g h.1 h.2.1).2 h.2.2).2)
        rw [h1, h0]; rfl
      · rw [hge] at hOnlyR0 ⊢
        have h0 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
              [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
               W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = gateTuple g1)).length = 0 :=
          hsub0 _ (fun g h => hne01 ((hOnlyR0 g h.1 h.2.1).1 h.2.2).2.symm)
        have h1 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
              [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
               W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = gateTuple g1)).length = 1 :=
          hsub1 _ (fun g h => ((hOnlyR0 g h.1 h.2.1).2 h.2.2).1)
            ⟨hmdR0, hD0.1, by simp only [gateTuple, hD0.2.2.2.2.2.2.1, hD0.2.2.2.2.2.2.2.1,
              hD0.2.2.2.2.2.2.2.2.1, hD0.2.2.2.2.2.2.2.2.2]⟩
        rw [h0, h1]; rfl
    have hL1 : ((List.finRange (2 ^ (m - 2))).flatMap fun g =>
        (List.finRange 3).filter fun k => decide (bankActive g k ∧ bankOpTuple g k = gateTuple gate)).length = 1 := by
      omega
    -- Extract the UNIQUE `(g, k)` from the length-1 flatMap!
    have hFlatPairs : (((List.finRange (2 ^ (m - 2))).flatMap fun g =>
          (List.finRange 3).map fun k => (g, k)).filter fun p =>
          decide (bankActive p.1 p.2 ∧ bankOpTuple p.1 p.2 = gateTuple gate)).length = 1 := by
      rw [filter_flatMap_eq]
      have hlenEq : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.flatMap fun g => ((List.finRange 3).map fun k => (g, k)).filter fun p =>
            decide (bankActive p.1 p.2 ∧ bankOpTuple p.1 p.2 = gateTuple gate)).length =
          (l.flatMap fun g => (List.finRange 3).filter fun k =>
            decide (bankActive g k ∧ bankOpTuple g k = gateTuple gate)).length := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.flatMap_cons, List.length_append, ih]
          congr 1
          rw [List.filter_map, List.length_map]; rfl
      rw [hlenEq]; exact hL1
    rcases List.length_eq_one_iff.mp hFlatPairs with ⟨⟨g, k⟩, hEqL⟩
    have hmemGK : (g, k) ∈ ((List.finRange (2 ^ (m - 2))).flatMap fun g' =>
        (List.finRange 3).map fun k' => (g', k')).filter fun p =>
        decide (bankActive p.1 p.2 ∧ bankOpTuple p.1 p.2 = gateTuple gate) := by
      rw [hEqL]; exact List.mem_singleton_self _
    obtain ⟨hact, htup⟩ := of_decide_eq_true (List.mem_filter.mp hmemGK).2
    refine ⟨g, k, hact, htup, fun g' k' hact' htup' => ?_⟩
    have hmem' : (g', k') ∈ ((List.finRange (2 ^ (m - 2))).flatMap fun g'' =>
        (List.finRange 3).map fun k'' => (g'', k'')).filter fun p =>
        decide (bankActive p.1 p.2 ∧ bankOpTuple p.1 p.2 = gateTuple gate) :=
      List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨g', List.mem_finRange g',
        List.mem_map.mpr ⟨k', List.mem_finRange k', rfl⟩⟩, decide_eq_true ⟨hact', htup'⟩⟩
    rw [hEqL, List.mem_singleton] at hmem'
    exact Prod.mk.inj hmem'
  -- Step C: Show `dagRegs` agrees with EVERY writer (`OP_CH_DAG_PUSH`, `s_DagAuth(.const)`, and active `s_E` bank)!
  have hPushReg : ∀ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .sFsmCh →
      fsmChOh (W g) ⟨11, by decide⟩ = 1 →
      dagRegs (W g 1 18 + W g 1 4).toNat = ⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩ := by
    intro g hmd h11
    dsimp only [dagRegs, dagRegsOfTrace]
    have hex : ∃ g' : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g') = .sFsmCh ∧
        fsmChOh (W g') ⟨11, by decide⟩ = 1 ∧ (W g' 1 18 + W g' 1 4).toNat = (W g 1 18 + W g 1 4).toNat :=
      ⟨g, hmd, h11, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hcs := Classical.choose_spec hex
    exact hPushOk.2 _ g hcs.1 hcs.2.1 hmd h11 (by
      rw [← gl_toNat_ofNat_self (W _ 1 18 + W _ 1 4), hcs.2.2, gl_toNat_ofNat_self])
  have hConstReg : ∀ (i : ℕ) (hi : i < dag.size) (reg : ℕ) (val : Goldilocks),
      dag[i]'hi = .const reg val → dagRegs reg = GoldilocksExt5.embed val := by
    intro i hi reg val hEnt
    dsimp only [dagRegs, dagRegsOfTrace]
    have hNoPush : ¬ ∃ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .sFsmCh ∧
        fsmChOh (W g) ⟨11, by decide⟩ = 1 ∧ (W g 1 18 + W g 1 4).toNat = reg := by
      rintro ⟨g, hmd, h11, hr⟩
      have hdisj := (hPushOk.1 g hmd h11).2 i hi
      rw [hEnt] at hdisj; exact hdisj hr
    have hex : ∃ (i' : ℕ) (hi' : i' < dag.size) (v : Goldilocks), dag[i']'hi' = .const reg v :=
      ⟨i, hi, val, hEnt⟩
    simp only [hNoPush, hex, ↓reduceDIte]
    have hcs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    have hSsaEq := hSsa.2.2.2.2 _ (Classical.choose_spec hex).1 i hi
    rw [hcs, hEnt] at hSsaEq
    rw [hSsaEq rfl]
  let bankOutVal (g : Fin (2 ^ (m - 2))) (k : Fin 3) : GoldilocksExt5 :=
    let invM := ext5InvMode (W g)
    let norm := (1 : Goldilocks) - invM
    if k.val = 0 then
      ⟨norm * W g 0 15 + invM * W g 0 5, norm * W g 0 16 + invM * W g 0 6,
       norm * W g 0 17 + invM * W g 0 7, norm * W g 0 18 + invM * W g 0 8,
       norm * W g 0 19 + invM * W g 0 9⟩
    else
      let bk : Fin 4 := ⟨k.val, by omega⟩
      ⟨W g bk 15, W g bk 16, W g bk 17, W g bk 18, W g bk 19⟩
  have hOpReg : ∀ (g : Fin (2 ^ (m - 2))) (k : Fin 3), bankActive g k →
      (W g 3 ⟨12 + k.val, by omega⟩).toNat ≠ dagInvSentinel ∧
      dagRegs (W g 3 ⟨12 + k.val, by omega⟩).toNat = bankOutVal g k := by
    intro g k hact
    obtain ⟨i, hi, g0, g1, hEnt, hMatch⟩ := hBankMatchesDag g k hact
    let gate := if bankOpTuple g k = gateTuple g0 then g0 else g1
    have hgateOr : gate = g0 ∨ gate = g1 := by
      dsimp only [gate]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hTupEq : bankOpTuple g k = gateTuple gate := by
      dsimp only [gate]; split_ifs with h0; exact h0; exact hMatch.resolve_left h0
    have hSsaI := hSsa.2.2.2.1 i hi; rw [hEnt] at hSsaI
    have hToLt : gate.to_ < dagInvSentinel := by
      rcases hgateOr with hge | hge <;> rw [hge]
      · exact hSsaI.2.2.2.1
      · unfold dagInvSentinel; omega
    have hToEq : (W g 3 ⟨12 + k.val, by omega⟩).toNat = gate.to_ := by
      have h3 := congrArg (fun l => l[3]?) hTupEq
      rw [hBankOutEq g k] at h3
      simp only [gateTuple, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h3
      rw [h3, gl_ofNat_toNat_eq_of_lt (by unfold dagInvSentinel Goldilocks.order at *; omega)]
    refine ⟨by omega, ?_⟩
    dsimp only [dagRegs, dagRegsOfTrace]
    have hNoPush : ¬ ∃ g' : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g') = .sFsmCh ∧
        fsmChOh (W g') ⟨11, by decide⟩ = 1 ∧
        (W g' 1 18 + W g' 1 4).toNat = (W g 3 ⟨12 + k.val, by omega⟩).toNat := by
      rintro ⟨g', hmd', h11', hr'⟩
      have hdisj := (hPushOk.1 g' hmd' h11').2 i hi
      rw [hEnt] at hdisj
      rcases hgateOr with hge | hge
      · rw [hge] at hToEq; exact hdisj.1 (hr'.trans hToEq)
      · rw [hge] at hToEq; exact hdisj.2 (hr'.trans hToEq)
    have hNoConst : ¬ ∃ (j : ℕ) (hj : j < dag.size) (val : Goldilocks),
        dag[j]'hj = .const (W g 3 ⟨12 + k.val, by omega⟩).toNat val := by
      rintro ⟨j, hj, val, hCJ⟩
      have hdisj := hSsa.2.2.2.2 j hj i hi
      rw [hCJ, hEnt] at hdisj
      rcases hgateOr with hge | hge
      · rw [hge] at hToEq; exact hdisj.1 hToEq
      · rw [hge] at hToEq; exact hdisj.2 hToEq
    have hex : ∃ (g' : Fin (2 ^ (m - 2))) (k' : Fin 3),
        whirVerRowModeOf (W g') = .sE ∧ (k'.val = 0 ∨ ext5InvMode (W g') = 0) ∧
        (W g' 3 ⟨12 + k'.val, by omega⟩).toNat = (W g 3 ⟨12 + k.val, by omega⟩).toNat :=
      ⟨g, k, hact.1, hact.2, rfl⟩
    simp only [hNoPush, hNoConst, hex, ↓reduceDIte]
    let g' := Classical.choose hex
    let k' := Classical.choose (Classical.choose_spec hex)
    have hcs := Classical.choose_spec (Classical.choose_spec hex)
    have hact' : bankActive g' k' := ⟨hcs.1, hcs.2.1⟩
    -- Prove `(g', k') = (g, k)` via SSA output-register uniqueness + `hDagGateUniqueBank`!
    obtain ⟨i', hi', a0, a1, hEnt', hMatch'⟩ := hBankMatchesDag g' k' hact'
    let gate' := if bankOpTuple g' k' = gateTuple a0 then a0 else a1
    have hgateOr' : gate' = a0 ∨ gate' = a1 := by
      dsimp only [gate']; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hTupEq' : bankOpTuple g' k' = gateTuple gate' := by
      dsimp only [gate']; split_ifs with h0; exact h0; exact hMatch'.resolve_left h0
    have hSsaI' := hSsa.2.2.2.1 i' hi'; rw [hEnt'] at hSsaI'
    have hToLt' : gate'.to_ < dagInvSentinel := by
      rcases hgateOr' with hge' | hge' <;> rw [hge']
      · exact hSsaI'.2.2.2.1
      · unfold dagInvSentinel; omega
    have hToEq' : (W g' 3 ⟨12 + k'.val, by omega⟩).toNat = gate'.to_ := by
      have h3 := congrArg (fun l => l[3]?) hTupEq'
      rw [hBankOutEq g' k'] at h3
      simp only [gateTuple, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h3
      rw [h3, gl_ofNat_toNat_eq_of_lt (by unfold dagInvSentinel Goldilocks.order at *; omega)]
    have hSameTo : gate'.to_ = gate.to_ := by rw [← hToEq', hcs.2.2, hToEq]
    have hSameI : i' = i := by
      by_contra hne
      have hd := hSsa.2.2.2.2 i' hi' i hi
      rw [hEnt', hEnt] at hd
      have hd' := hd hne
      rcases hgateOr' with hge' | hge' <;> rcases hgateOr with hge | hge <;>
        (rw [hge', hge] at hSameTo; omega)
    have hSameGate : gate' = gate := by
      subst hSameI
      rw [hEnt] at hEnt'
      obtain ⟨ha0, ha1⟩ := DagEntry.ops.inj hEnt'
      rcases hgateOr' with hge' | hge' <;> rcases hgateOr with hge | hge
      · rw [hge', hge]; exact ha0.symm
      · exfalso; rw [hge', hge, ← ha0] at hSameTo; exact hSsaI.2.2.2.2.2.2.2.2 hSameTo
      · exfalso; rw [hge', hge, ← ha1] at hSameTo; exact hSsaI.2.2.2.2.2.2.2.2 hSameTo.symm
      · rw [hge', hge]; exact ha1.symm
    rw [hSameGate] at hTupEq'
    obtain ⟨gU, kU, _, _, hUniq⟩ := hDagGateUniqueBank i hi g0 g1 hEnt gate hgateOr
    have h1 := hUniq g k hact hTupEq
    have h2 := hUniq g' k' hact' hTupEq'
    have hgk : g' = g ∧ k' = k := ⟨h2.1.trans h1.1.symm, h2.2.trans h1.2.symm⟩
    change bankOutVal g' k' = bankOutVal g k
    rw [hgk.1, hgk.2]
  -- Step D: **KEY EXT5 BUS SOUNDNESS LEMMA:**
  -- For EVERY `(+1, tagExt5Bus, [r, v0, v1, v2, v3, v4]) ∈ whirVerTraceBusItems phaseTable W`:
  -- `r.toNat ≠ dagInvSentinel` AND `⟨v0, v1, v2, v3, v4⟩ = dagRegs r.toNat`!
  have hExt5ReaderSound : ∀ {r v0 v1 v2 v3 v4 : Goldilocks},
      (1, tagExt5Bus, [r, v0, v1, v2, v3, v4]) ∈ whirVerTraceBusItems phaseTable W →
      r.toNat ≠ dagInvSentinel ∧
      (⟨v0, v1, v2, v3, v4⟩ : GoldilocksExt5) = dagRegs r.toNat := by
    intro r v0 v1 v2 v3 v4 hex
    -- Suppose for contradiction that EITHER `r.toNat = dagInvSentinel` OR `⟨v0..v4⟩ ≠ dagRegs r.toNat`.
    -- Then EVERY item in bucket `(tagExt5Bus, [r, v0..v4])` has multiplicity `0` or `1` (ZERO writers in this bucket)!
    by_contra hbad
    have hNoWriter : ∀ it ∈ ((List.finRange (2 ^ (m - 2))).flatMap (whirVerRowBusItems phaseTable W) ++
          negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)),
        it.2.1 = tagExt5Bus → it.2.2 = [r, v0, v1, v2, v3, v4] → it.1 = 0 ∨ it.1 = 1 := by
      intro it hit htag hvals
      rcases List.mem_append.mp hit with htr | hpub
      · rcases List.mem_flatMap.mp htr with ⟨g, _, hm⟩
        unfold whirVerRowBusItems at hm; dsimp only at hm
        cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hm
        · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hm)
        · -- `sE`
          unfold ext5DagBusItems at hm
          rcases List.mem_append.mp hm with hL | hR
          · rcases List.mem_append.mp hL with hLL | hLR
            · rcases List.mem_append.mp hLL with hB0 | hB1
              · -- bank 0
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hB0
                rcases hB0 with rfl | rfl | rfl | rfl
                · exact Or.inr rfl
                · rcases hInvMBool g hmd with h0 | h1
                  · exact Or.inr (by dsimp only; rw [h0]; decide)
                  · exact Or.inl (by dsimp only; rw [h1]; decide)
                · rcases hInvMBool g hmd with h0 | h1
                  · exact Or.inr (by dsimp only; rw [h0]; decide)
                  · exact Or.inl (by dsimp only; rw [h1]; decide)
                · -- bank 0 writer: `r = W g 3 12`, `⟨v0..v4⟩ = bankOutVal g 0` → contradicts `hbad`!
                  exfalso; apply hbad
                  dsimp only at hvals
                  rcases List.cons.inj hvals with ⟨er, hvals⟩
                  rcases List.cons.inj hvals with ⟨e0, hvals⟩
                  rcases List.cons.inj hvals with ⟨e1, hvals⟩
                  rcases List.cons.inj hvals with ⟨e2, hvals⟩
                  rcases List.cons.inj hvals with ⟨e3, hvals⟩
                  rcases List.cons.inj hvals with ⟨e4, _⟩
                  have hOp0 := hOpReg g ⟨0, by decide⟩ ⟨hmd, Or.inl rfl⟩
                  change (W g 3 12).toNat ≠ dagInvSentinel ∧ dagRegs (W g 3 12).toNat = bankOutVal g ⟨0, by decide⟩ at hOp0
                  refine ⟨er ▸ hOp0.1, ?_⟩
                  rw [← er, hOp0.2]; dsimp only [bankOutVal]
                  simp only [↓reduceIte]
                  cases e0; cases e1; cases e2; cases e3; cases e4; rfl
              · -- bank 1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hB1
                rcases hB1 with rfl | rfl | rfl | rfl
                · rcases hInvMBool g hmd with h0 | h1
                  · exact Or.inr (by dsimp only; rw [h0]; decide)
                  · exact Or.inl (by dsimp only; rw [h1]; decide)
                · rcases hInvMBool g hmd with h0 | h1
                  · exact Or.inr (by dsimp only; rw [h0]; decide)
                  · exact Or.inl (by dsimp only; rw [h1]; decide)
                · rcases hInvMBool g hmd with h0 | h1
                  · exact Or.inr (by dsimp only; rw [h0]; decide)
                  · exact Or.inl (by dsimp only; rw [h1]; decide)
                · rcases hInvMBool g hmd with h0 | h1
                  · exfalso; apply hbad
                    dsimp only at hvals
                    rcases List.cons.inj hvals with ⟨er, hvals⟩
                    rcases List.cons.inj hvals with ⟨e0, hvals⟩
                    rcases List.cons.inj hvals with ⟨e1, hvals⟩
                    rcases List.cons.inj hvals with ⟨e2, hvals⟩
                    rcases List.cons.inj hvals with ⟨e3, hvals⟩
                    rcases List.cons.inj hvals with ⟨e4, _⟩
                    have hOp1 := hOpReg g ⟨1, by decide⟩ ⟨hmd, Or.inr h0⟩
                    change (W g 3 13).toNat ≠ dagInvSentinel ∧ dagRegs (W g 3 13).toNat = bankOutVal g ⟨1, by decide⟩ at hOp1
                    change W g 3 13 = r at er
                    refine ⟨er ▸ hOp1.1, ?_⟩
                    rw [← er, hOp1.2]; dsimp only [bankOutVal]
                    simp only [Nat.one_ne_zero, ↓reduceIte]
                    cases e0; cases e1; cases e2; cases e3; cases e4; rfl
                  · exact Or.inl (toZMod_injective (by
                      simp [h1, Goldilocks.toZMod_neg, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
                        Goldilocks.toZMod_one, Goldilocks.toZMod_zero]))
            · -- bank 2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hLR
              rcases hLR with rfl | rfl | rfl | rfl
              · rcases hInvMBool g hmd with h0 | h1
                · exact Or.inr (by dsimp only; rw [h0]; decide)
                · exact Or.inl (by dsimp only; rw [h1]; decide)
              · rcases hInvMBool g hmd with h0 | h1
                · exact Or.inr (by dsimp only; rw [h0]; decide)
                · exact Or.inl (by dsimp only; rw [h1]; decide)
              · rcases hInvMBool g hmd with h0 | h1
                · exact Or.inr (by dsimp only; rw [h0]; decide)
                · exact Or.inl (by dsimp only; rw [h1]; decide)
              · rcases hInvMBool g hmd with h0 | h1
                · exfalso; apply hbad
                  dsimp only at hvals
                  rcases List.cons.inj hvals with ⟨er, hvals⟩
                  rcases List.cons.inj hvals with ⟨e0, hvals⟩
                  rcases List.cons.inj hvals with ⟨e1, hvals⟩
                  rcases List.cons.inj hvals with ⟨e2, hvals⟩
                  rcases List.cons.inj hvals with ⟨e3, hvals⟩
                  rcases List.cons.inj hvals with ⟨e4, _⟩
                  have hOp2 := hOpReg g ⟨2, by decide⟩ ⟨hmd, Or.inr h0⟩
                  change (W g 3 14).toNat ≠ dagInvSentinel ∧ dagRegs (W g 3 14).toNat = bankOutVal g ⟨2, by decide⟩ at hOp2
                  change W g 3 14 = r at er
                  refine ⟨er ▸ hOp2.1, ?_⟩
                  rw [← er, hOp2.2]; dsimp only [bankOutVal]
                  simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
                  cases e0; cases e1; cases e2; cases e3; cases e4; rfl
                · exact Or.inl (toZMod_injective (by
                    simp [h1, Goldilocks.toZMod_neg, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
                      Goldilocks.toZMod_one, Goldilocks.toZMod_zero]))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
            rcases hR with rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
        · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hm)
        · -- `sFsmCh`
          unfold fsmChBusItems fsmHeaderBusItems at hm
          rcases List.mem_append.mp hm with hL | hR
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
            rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
            rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals try (dsimp only at htag; exact absurd htag (by decide))
            · -- `oh 11` (`OP_CH_DAG_PUSH`)
              rcases C.fsmChOh_bool hmd ⟨11, by decide⟩ with h11_0 | h11_1
              · exact Or.inl (by
                  dsimp only; rw [h11_0]
                  exact toZMod_injective (by simp [Goldilocks.toZMod_neg, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero]))
              · exfalso; apply hbad
                dsimp only at hvals
                rcases List.cons.inj hvals with ⟨er, hvals⟩
                rcases List.cons.inj hvals with ⟨e0, hvals⟩
                rcases List.cons.inj hvals with ⟨e1, hvals⟩
                rcases List.cons.inj hvals with ⟨e2, hvals⟩
                rcases List.cons.inj hvals with ⟨e3, hvals⟩
                rcases List.cons.inj hvals with ⟨e4, _⟩
                refine ⟨er ▸ (hPushOk.1 g hmd h11_1).1, ?_⟩
                rw [← er, hPushReg g hmd h11_1, ← e0, ← e1, ← e2, ← e3, ← e4]
            · -- `oh 12` (`OP_CH_DAG_POP`)
              exact C.fsmChOh_bool hmd ⟨12, by decide⟩
        · -- `sDagAuth`
          unfold sDagAuthBusItems at hm
          rcases List.mem_append.mp hm with hL | hR
          · rcases List.mem_flatMap.mp hL with ⟨_, _, hx⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
            rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals try (dsimp only at htag; exact absurd htag (by decide))
            obtain ⟨hi, hDec⟩ := hDagRowDecoded g hmd
            cases hEnt : dag[(W g 0 0).toNat]'hi with
            | ops g0 g1 =>
              rw [hEnt] at hDec
              exact Or.inl (by dsimp only; rw [hDec.2.1]; decide)
            | const reg val =>
              rw [hEnt] at hDec
              exfalso; apply hbad
              dsimp only at hvals
              rcases List.cons.inj hvals with ⟨er, hvals⟩
              rcases List.cons.inj hvals with ⟨e0, hvals⟩
              rcases List.cons.inj hvals with ⟨e1, hvals⟩
              rcases List.cons.inj hvals with ⟨e2, hvals⟩
              rcases List.cons.inj hvals with ⟨e3, hvals⟩
              rcases List.cons.inj hvals with ⟨e4, _⟩
              have hRegLt : reg < dagInvSentinel := by
                have := hSsa.2.2.2.1 (W g 0 0).toNat hi; rwa [hEnt] at this
              have hrToNat : r.toNat = reg := by
                have hregEq : W g 1 ⟨8, by omega⟩ + Goldilocks.ofNat 256 * W g 1 ⟨8 + 1, by omega⟩ =
                    Goldilocks.ofNat reg := hDec.2.1
                rw [← er, hregEq, gl_ofNat_toNat_eq_of_lt (by unfold dagInvSentinel Goldilocks.order at *; omega)]
              refine ⟨by omega, ?_⟩
              rw [hrToNat, hConstReg _ hi reg val hEnt, ← e0, ← e1, ← e2, ← e3, ← e4, hDec.2.2]
              rfl
        · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hm)
      · rcases C.pubItems_tag hpub with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide)
    -- Every item in bucket `(tagExt5Bus, [r, v0..v4])` has multiplicity `0` or `1`, AND `(1, ...)` is in it!
    have h0 := glBus_netFlowInt_eq_zero T.hwt T.hbal T.bus_length_lt tagExt5Bus (by decide)
      [r, v0, v1, v2, v3, v4] rfl (fun it hi ht hv =>
        (hNoWriter it hi ht hv).elim Or.inl (fun h => Or.inr (Or.inl h)))
    have hpos : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.2.1 = tagExt5Bus → it.2.2 = [r, v0, v1, v2, v3, v4] → it.1 = 0 ∨ it.1 = 1) →
        0 ≤ glNetFlowInt l tagExt5Bus [r, v0, v1, v2, v3, v4] ∧
        ((1, tagExt5Bus, [r, v0, v1, v2, v3, v4]) ∈ l → 1 ≤ glNetFlowInt l tagExt5Bus [r, v0, v1, v2, v3, v4]) := by
      intro l; induction l with
      | nil => intro _; exact ⟨by simp [glNetFlowInt], fun h => by cases h⟩
      | cons a tl ih =>
        intro hall
        have iht := ih fun x hx => hall x (List.mem_cons_of_mem a hx)
        have hstep : glNetFlowInt (a :: tl) tagExt5Bus [r, v0, v1, v2, v3, v4] =
            (if a.2.1 = tagExt5Bus ∧ a.2.2 = [r, v0, v1, v2, v3, v4] then glSignInt a.1 else 0) +
            glNetFlowInt tl tagExt5Bus [r, v0, v1, v2, v3, v4] := by
          unfold glNetFlowInt; simp only [List.filter_cons]
          by_cases hm : a.2.1 = tagExt5Bus ∧ a.2.2 = [r, v0, v1, v2, v3, v4] <;> simp [hm]
        rw [hstep]
        by_cases hm : a.2.1 = tagExt5Bus ∧ a.2.2 = [r, v0, v1, v2, v3, v4]
        · rcases hall a List.mem_cons_self hm.1 hm.2 with ha0 | ha1
          · refine ⟨by simp [hm, ha0, glSignInt_zero]; omega, fun hmem => ?_⟩
            rcases List.mem_cons.mp hmem with rfl | htl
            · dsimp only at ha0; exact absurd ha0 (by decide)
            · simp [hm, ha0, glSignInt_zero]; have := iht.2 htl; omega
          · refine ⟨by simp [hm, ha1, glSignInt_one]; omega, fun _ => ?_⟩
            simp [hm, ha1, glSignInt_one]; omega
        · refine ⟨by simp [hm]; exact iht.1, fun hmem => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd ⟨rfl, rfl⟩ hm
          · simp [hm]; exact iht.2 htl
    have hge1 := (hpos _ hNoWriter).2 (List.mem_append_left _ hex)
    omega
  -- Step E: Assemble `DagSatisfied dag dagRegs` AND `rpc0`/`rpc11`/`rpc12`!
  refine ⟨fun i hi => ?_, fun g hmd => ⟨fun h0 => ?_, fun h11 => hPushReg g hmd h11, fun h12 => ?_⟩⟩
  · -- Prove `DagEntrySat dagRegs (dag[i]'hi)`:
    cases hEnt : dag[i]'hi with
    | const reg val => exact hConstReg i hi reg val hEnt
    | ops g0 g1 =>
      have hGateSat : ∀ gate : DagGate, (gate = g0 ∨ gate = g1) → DagGateSat dagRegs gate := by
        intro gate hgateOr
        obtain ⟨g, k, hact, htup, _⟩ := hDagGateUniqueBank i hi g0 g1 hEnt gate hgateOr
        have hSsaI := hSsa.2.2.2.1 i hi; rw [hEnt] at hSsaI
        have hLt65 : gate.ta < 65536 ∧ gate.tb < 65536 ∧ gate.td < 65536 ∧ gate.to_ < dagInvSentinel := by
          rcases hgateOr with rfl | rfl
          · exact ⟨hSsaI.1, hSsaI.2.1, hSsaI.2.2.1, hSsaI.2.2.2.1⟩
          · exact ⟨hSsaI.2.2.2.2.1, hSsaI.2.2.2.2.2.1, hSsaI.2.2.2.2.2.2.1, by unfold dagInvSentinel; omega⟩
        have hsE : selE (W g) = 1 := (C.mode_iff g).2.2.2.2.2.2.1.mpr hact.1
        have hExt5Res := C.hExt5DagRes g
        have hFmaBank : ∀ bk : Fin 3,
            ext5OfCoords (ext5Out (W g) bk) =
              ext5OfCoords (ext5A (W g) bk) * ext5OfCoords (ext5B (W g) bk) + ext5OfCoords (ext5D (W g) bk) :=
          ext5FmaBank_sound (W g) hsE hExt5Res
        have hOpR := (hOpReg g k hact).2
        unfold DagGateSat
        by_cases hInv : gate.td = dagInvSentinel
        · -- Inversion gate (`gate.td = dagInvSentinel`): MUST be Bank 0 with `invM = 1`!
          simp only [hInv, ↓reduceIte]
          have hInvM1 : ext5InvMode (W g) = 1 ∧ k.val = 0 := by
            rcases hInvMBool g hact.1 with h0 | h1
            · -- If `invM = 0`, `norm = 1`, bank `k` reads `td = dagInvSentinel` on `TAG_EXT5_BUS`, impossible!
              exfalso
              have hnorm : (1 : Goldilocks) - ext5InvMode (W g) = 1 := by rw [h0]; decide
              have hTdEq : W g 3 ⟨9 + k.val, by omega⟩ = Goldilocks.ofNat dagInvSentinel := by
                have h2 := congrArg (fun l => l[2]?) htup
                unfold bankOpTuple gateTuple at h2
                fin_cases k
                · dsimp only at h2 ⊢
                  rw [hnorm, h0] at h2
                  have h1m : (1 : Goldilocks) * W g 3 9 + 0 * Goldilocks.ofNat dagInvSentinel = W g 3 9 :=
                    toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
                  rw [h1m] at h2
                  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
                  change W g 3 9 = Goldilocks.ofNat dagInvSentinel
                  rw [h2, hInv]
                · dsimp only at h2 ⊢
                  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
                  change W g 3 10 = Goldilocks.ofNat dagInvSentinel
                  rw [h2, hInv]
                · dsimp only at h2 ⊢
                  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
                  change W g 3 11 = Goldilocks.ofNat dagInvSentinel
                  rw [h2, hInv]
              have hMemD : (1, tagExt5Bus, [Goldilocks.ofNat dagInvSentinel,
                  W g ⟨k.val, by omega⟩ 10, W g ⟨k.val, by omega⟩ 11, W g ⟨k.val, by omega⟩ 12,
                  W g ⟨k.val, by omega⟩ 13, W g ⟨k.val, by omega⟩ 14]) ∈ whirVerTraceBusItems phaseTable W :=
                List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
                  unfold whirVerRowBusItems; dsimp only; rw [hact.1]; dsimp only
                  rw [← hTdEq]; exact (ext5DagBusItems_mem_reads (W g) h0 k).2.2⟩
              have hNe := (hExt5ReaderSound hMemD).1
              rw [gl_ofNat_toNat_eq_of_lt (by unfold dagInvSentinel Goldilocks.order; decide)] at hNe
              exact hNe rfl
            · exact ⟨h1, hact.2.resolve_right (by rw [h1]; decide)⟩
          have hk0 : k = ⟨0, by decide⟩ := Fin.ext hInvM1.2
          subst hk0
          -- Extract `ta` and `to_` from `htup`:
          unfold bankOpTuple gateTuple at htup; dsimp only at htup
          rcases List.cons.inj htup with ⟨eta, htup⟩
          rcases List.cons.inj htup with ⟨_, htup⟩
          rcases List.cons.inj htup with ⟨_, htup⟩
          rcases List.cons.inj htup with ⟨eto, _⟩
          have hMemA : (1, tagExt5Bus, [W g 3 3, W g 0 0, W g 0 1, W g 0 2, W g 0 3, W g 0 4]) ∈
              whirVerTraceBusItems phaseTable W :=
            List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
              unfold whirVerRowBusItems; dsimp only; rw [hact.1]; dsimp only; unfold ext5DagBusItems
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))⟩
          have hA := (hExt5ReaderSound hMemA).2
          rw [eta, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)] at hA
          have hOut : dagRegs gate.to_ = ext5OfCoords (ext5B (W g) 0) := by
            have h := hOpR
            change dagRegs (W g 3 12).toNat = bankOutVal g ⟨0, by decide⟩ at h
            rw [eto, gl_ofNat_toNat_eq_of_lt (by unfold dagInvSentinel Goldilocks.order at *; omega)] at h
            rw [h]; dsimp only [bankOutVal]
            have hnorm : (1 : Goldilocks) - ext5InvMode (W g) = 0 := by rw [hInvM1.1]; decide
            have h01 : ∀ a b : Goldilocks, (0 : Goldilocks) * a + 1 * b = b := fun a b =>
              toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
            simp only [↓reduceIte]
            rw [hnorm, hInvM1.1]
            simp only [h01]
            rfl
          -- From `ext5DagResiduals` when `selE = 1, invM = 1`: `d_0 = 0` and `out_0 = 1`!
          have hD0 : ext5OfCoords (ext5D (W g) 0) = GoldilocksExt5.zero := by
            have hcoord : ∀ r : Fin 5, ext5D (W g) 0 r = 0 := fun r => by
              have hr : selE (W g) * ext5InvMode (W g) * ext5D (W g) 0 r = Goldilocks.zero :=
                hExt5Res _ (by
                  unfold ext5DagResiduals
                  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_cons_self⟩))
              have hm : selE (W g) * (ext5InvMode (W g) * ext5D (W g) 0 r) = Goldilocks.zero :=
                toZMod_injective (by
                  have hz := congrArg Goldilocks.toZMod hr
                  simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)
              have hm2 := gl_mul_eq_zero_of_one hsE hm
              rw [hInvM1.1] at hm2; exact gl_mul_eq_zero_of_one rfl hm2
            unfold ext5OfCoords; simp [hcoord]; rfl
          have hO0 : ext5OfCoords (ext5Out (W g) 0) = GoldilocksExt5.one := by
            have hcoord : ∀ r : Fin 5, ext5Out (W g) 0 r = (if r.val == 0 then (1 : Goldilocks) else 0) := fun r => by
              have hr : selE (W g) * ext5InvMode (W g) * (ext5Out (W g) 0 r - (if r.val == 0 then (1 : Goldilocks) else 0)) = Goldilocks.zero :=
                hExt5Res _ (by
                  unfold ext5DagResiduals
                  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_cons_of_mem _ List.mem_cons_self⟩))
              have hm : selE (W g) * (ext5InvMode (W g) * (ext5Out (W g) 0 r - (if r.val == 0 then (1 : Goldilocks) else 0))) = Goldilocks.zero :=
                toZMod_injective (by
                  have hz := congrArg Goldilocks.toZMod hr
                  simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)
              have hm2 := gl_mul_eq_zero_of_one hsE hm
              rw [hInvM1.1] at hm2
              exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one rfl hm2)
            unfold ext5OfCoords; simp [hcoord]; rfl
          have hFma0 := hFmaBank 0
          rw [hD0, hO0] at hFma0
          rw [← hA, hOut]
          apply toModel_injective
          have hm := congrArg GoldilocksExt5.toModel hFma0
          rw [GoldilocksExt5.toModel_add, ext5_toModel_zero, add_zero] at hm
          exact hm.symm
        · -- Normal FMA gate (`gate.td ≠ dagInvSentinel`): MUST have `invM = 0`!
          simp only [hInv, ↓reduceIte]
          have hInvM0 : ext5InvMode (W g) = 0 := by
            rcases hInvMBool g hact.1 with h0 | h1
            · exact h0
            · exfalso
              have hk0 : k = ⟨0, by decide⟩ := Fin.ext (hact.2.resolve_right (by rw [h1]; decide))
              subst hk0
              have h2 := congrArg (fun l => l[2]?) htup
              have hnorm : (1 : Goldilocks) - ext5InvMode (W g) = 0 := by rw [h1]; decide
              have h01 : (0 : Goldilocks) * W g 3 9 + 1 * Goldilocks.ofNat dagInvSentinel =
                  Goldilocks.ofNat dagInvSentinel :=
                toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
              unfold bankOpTuple gateTuple at h2; dsimp only at h2
              rw [hnorm, h1, h01] at h2
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
              exact hInv (gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega)
                (by unfold dagInvSentinel Goldilocks.order; decide) h2.symm)
          have hnorm : (1 : Goldilocks) - ext5InvMode (W g) = 1 := by rw [hInvM0]; decide
          have hCoords : W g 3 ⟨3 + k.val, by omega⟩ = Goldilocks.ofNat gate.ta ∧
              W g 3 ⟨6 + k.val, by omega⟩ = Goldilocks.ofNat gate.tb ∧
              W g 3 ⟨9 + k.val, by omega⟩ = Goldilocks.ofNat gate.td ∧
              W g 3 ⟨12 + k.val, by omega⟩ = Goldilocks.ofNat gate.to_ := by
            unfold bankOpTuple gateTuple at htup
            fin_cases k
            · dsimp only at htup ⊢
              rw [hnorm, hInvM0] at htup
              have h10 : ∀ a : Goldilocks, (1 : Goldilocks) * a = a := fun a =>
                toZMod_injective (by simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_one])
              have h10b : ∀ a b : Goldilocks, (1 : Goldilocks) * a + 0 * b = a := fun a b =>
                toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
              rw [h10, h10b] at htup
              rcases List.cons.inj htup with ⟨e1, htup⟩
              rcases List.cons.inj htup with ⟨e2, htup⟩
              rcases List.cons.inj htup with ⟨e3, htup⟩
              rcases List.cons.inj htup with ⟨e4, _⟩
              exact ⟨e1, e2, e3, e4⟩
            · dsimp only at htup ⊢
              rcases List.cons.inj htup with ⟨e1, htup⟩
              rcases List.cons.inj htup with ⟨e2, htup⟩
              rcases List.cons.inj htup with ⟨e3, htup⟩
              rcases List.cons.inj htup with ⟨e4, _⟩
              exact ⟨e1, e2, e3, e4⟩
            · dsimp only at htup ⊢
              rcases List.cons.inj htup with ⟨e1, htup⟩
              rcases List.cons.inj htup with ⟨e2, htup⟩
              rcases List.cons.inj htup with ⟨e3, htup⟩
              rcases List.cons.inj htup with ⟨e4, _⟩
              exact ⟨e1, e2, e3, e4⟩
          have hReads := ext5DagBusItems_mem_reads (W g) hInvM0 k
          have hA : dagRegs gate.ta = ext5OfCoords (ext5A (W g) k) := by
            have hmem : (1, tagExt5Bus, [W g 3 ⟨3 + k.val, by omega⟩,
                W g ⟨k.val, by omega⟩ 0, W g ⟨k.val, by omega⟩ 1, W g ⟨k.val, by omega⟩ 2,
                W g ⟨k.val, by omega⟩ 3, W g ⟨k.val, by omega⟩ 4]) ∈ whirVerTraceBusItems phaseTable W :=
              List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
                unfold whirVerRowBusItems; dsimp only; rw [hact.1]; exact hReads.1⟩
            have hs := (hExt5ReaderSound hmem).2
            rw [hCoords.1, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)] at hs
            exact hs.symm
          have hB : dagRegs gate.tb = ext5OfCoords (ext5B (W g) k) := by
            have hmem : (1, tagExt5Bus, [W g 3 ⟨6 + k.val, by omega⟩,
                W g ⟨k.val, by omega⟩ 5, W g ⟨k.val, by omega⟩ 6, W g ⟨k.val, by omega⟩ 7,
                W g ⟨k.val, by omega⟩ 8, W g ⟨k.val, by omega⟩ 9]) ∈ whirVerTraceBusItems phaseTable W :=
              List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
                unfold whirVerRowBusItems; dsimp only; rw [hact.1]; exact hReads.2.1⟩
            have hs := (hExt5ReaderSound hmem).2
            rw [hCoords.2.1, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)] at hs
            exact hs.symm
          have hD : dagRegs gate.td = ext5OfCoords (ext5D (W g) k) := by
            have hmem : (1, tagExt5Bus, [W g 3 ⟨9 + k.val, by omega⟩,
                W g ⟨k.val, by omega⟩ 10, W g ⟨k.val, by omega⟩ 11, W g ⟨k.val, by omega⟩ 12,
                W g ⟨k.val, by omega⟩ 13, W g ⟨k.val, by omega⟩ 14]) ∈ whirVerTraceBusItems phaseTable W :=
              List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
                unfold whirVerRowBusItems; dsimp only; rw [hact.1]; exact hReads.2.2⟩
            have hs := (hExt5ReaderSound hmem).2
            rw [hCoords.2.2.1, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)] at hs
            exact hs.symm
          have hOut : dagRegs gate.to_ = ext5OfCoords (ext5Out (W g) k) := by
            have h := hOpR
            rw [hCoords.2.2.2, gl_ofNat_toNat_eq_of_lt (by unfold dagInvSentinel Goldilocks.order at *; omega)] at h
            rw [h]; dsimp only [bankOutVal]
            have h10b : ∀ a b : Goldilocks, (1 : Goldilocks) * a + 0 * b = a := fun a b =>
              toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
            fin_cases k
            · dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hnorm, hInvM0]; simp only [h10b]; rfl
            · dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]; rfl
            · dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]; rfl
          rw [hA, hB, hD, hOut]
          exact hFmaBank k
      exact ⟨hGateSat g0 (Or.inl rfl), hGateSat g1 (Or.inr rfl)⟩
  · -- `rpc0` (`fsmChOh 0 = 1`)
    refine hPubClient g (by show whirVerRowModeOf (W g) ≠ .dPub; rw [hmd]; decide) _ _ _ _ _ ?_
    unfold whirVerRowBusItems; dsimp only; rw [hmd]; dsimp only; unfold fsmChBusItems
    rw [← h0]
    exact List.mem_append_right _ (by simp [List.mem_cons])
  · -- `rpc12` (`fsmChOh 12 = 1`)
    have hmem : (1, tagExt5Bus, [W g 1 18 + W g 1 4, W g 0 0, W g 0 1, W g 0 2, W g 0 3, W g 0 4]) ∈
        whirVerTraceBusItems phaseTable W :=
      List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        unfold whirVerRowBusItems; dsimp only; rw [hmd]; dsimp only; unfold fsmChBusItems
        rw [← h12]
        exact List.mem_append_right _ (by simp [List.mem_cons])⟩
    exact (hExt5ReaderSound hmem).2.symm

end Cryptix.CertiWHIR.Exec.TraceExtract
