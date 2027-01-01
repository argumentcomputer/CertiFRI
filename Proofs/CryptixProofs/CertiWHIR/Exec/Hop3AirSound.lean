import Cryptix.CertiWHIR.Hop3Air
import CryptixProofs.CertiWHIR.Exec.Ext5AirSound
import CryptixProofs.CertiWHIR.Exec.Blake2b512AirSound
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound

/-!
# Soundness & Refinement Proofs for `Cryptix.CertiWHIR.Hop3Air` (`CoreChipAir` v2, Fixed-VK `BatchVerifierV7`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide` Lean 4 soundness proofs for the
`Ix 0.6.0` Option D2 (`WHIR-in-WHIR`) fixed-VK `Hop 3` verifier (`S ≤ 8` shards of pinned
`aggregation-v7{,-a,-c}`, `CoreChipAir` v2, pinned to §8.7 `hop3Cdhz25ProdConfig`):

1. **Production §8.7 ROM Config & `CDHZ25` 128-bit PQ Floor Certificates:**
   - `hop3Cdhz25ProdConfig_valid`, `meetsCdhz25FloorHop3_rejects_mla1`,
     `meetsCdhz25FloorHop3_sound`, `hop3TierParams_valid`.
2. **`S ≤ 8` Monotone Shard Activation & Cross-Shard LogUp Closure Soundness:**
   - `shardActivationResiduals_sound`, `crossShardLogup_eq_foldl`.
3. **Executable `CoreChipAir` v2 `Hop 3` Binding & `TAG_PUB_IO` Recovery:**
   - `verifyBoundHop3TransparentForProgWith_binds_root0_and_whir`,
     `verifyBoundHop3TransparentWith_binds_root0_and_whir` (pinned to §8.7 `hop3Cdhz25ProdConfig`),
     `hop3_pub_io_balance_implies_exact_digests`.
4. **Pin-Dependent Soundness Theorems:**
   - `pinnedAggregationV7_pairwise_distinct`, `isPinnedAggregationVk_iff`,
     `verifyBoundHop3PinnedWith_binds_pinned_vk`, and `hop3_air_implies_batch_v7_accept` live in
     `CryptixProofs.CertiWHIR.Exec.Hop3PinsSound` (same namespace).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
  Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.Merkle.Blake2b8Way
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound
open scoped BigOperators

/-! ## 1. §8.7 `Hop 3` Config & `CDHZ25` Floor Soundness -/

/-- The §8.7 pinned production `Hop 3` `PROG_VERIFY_BATCH_V7` (`cdhz25 = true`) configuration
has valid geometry (`8 ∣ 24872`, `24872 < 0xFFFF`, `1 ≤ 36662 ≤ 65536`). -/
theorem hop3Cdhz25ProdConfig_valid : hop3Cdhz25ProdConfig.isValid = true := by
  decide

/-- Negative control: `meetsCdhz25FloorHop3` unconditionally rejects retired legacy binary folding
(`maxLogArity = 1`) fail-closed! -/
theorem meetsCdhz25FloorHop3_rejects_mla1 (cap : Nat) (fri : FriParams)
    (h1 : fri.maxLogArity = 1) :
    meetsCdhz25FloorHop3 cap fri = false := by
  unfold meetsCdhz25FloorHop3
  simp [h1]

/-- Exact soundness characterization of `meetsCdhz25FloorHop3`: acceptance enforces
`cap = 0`, `commitPowBits = 0`, `queryPowBits = 28`, `logFinalPolyLen = 8`,
contractive folding `maxLogArity ∈ {3, 4}`, and `(lb = 3 ∧ q ≥ 187) ∨ (lb = 4 ∧ q ≥ 136)`. -/
theorem meetsCdhz25FloorHop3_sound {cap : Nat} {fri : FriParams}
    (h : meetsCdhz25FloorHop3 cap fri = true) :
    cap = 0 ∧ fri.commitPowBits = 0 ∧ fri.queryPowBits = 28 ∧
    fri.logFinalPolyLen = 8 ∧ (fri.maxLogArity = 3 ∨ fri.maxLogArity = 4) ∧
    ((fri.logBlowup = 3 ∧ 187 ≤ fri.numQueries) ∨
     (fri.logBlowup = 4 ∧ 136 ≤ fri.numQueries)) := by
  unfold meetsCdhz25FloorHop3 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hcap, hcpow⟩, hqpow⟩, hbranch⟩ := h
  refine ⟨hcap, hcpow, hqpow, ?_⟩
  rcases hbranch with (⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩ | ⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩) | ⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩
  · exact ⟨hlfp, hmla, Or.inl ⟨hlb, hq⟩⟩
  · exact ⟨hlfp, hmla, Or.inr ⟨hlb, by omega⟩⟩
  · exact ⟨hlfp, Or.inl hmla, Or.inr ⟨hlb, by omega⟩⟩

/-- All 3 certified `Hop 3` WHIR tiers (`S = 1`, `S ≤ 5`, `S ≤ 8`) are structurally valid
transparent `20`-column WHIR parameter sets. -/
theorem hop3TierParams_valid :
    ∀ t : Hop3Tier,
      (hop3TierParams t).shapeValid = true ∧
      (hop3TierParams t).mode = .transparent ∧
      (hop3TierParams t).numCols = 20 := by
  intro t
  cases t <;> decide

/-! ## 2. `S ≤ 8` Monotone Shard Activation & Cross-Shard LogUp Closure Soundness -/

/-- **Monotone `S ≤ 8` Shard-Activation Prefix Theorem (`whir-d2-interface-spec.md` §3.2):**
Whenever all `shardActivationResiduals active` vanish over `Goldilocks`, there exists a unique
active shard count `S` with `1 ≤ S ≤ 8` such that:
- `active s = 1` for every `s.val < S`, and
- `active s = 0` for every `S ≤ s.val`! -/
theorem shardActivationResiduals_sound (active : Fin 8 → Goldilocks)
    (h : ∀ r ∈ shardActivationResiduals active, r = Goldilocks.zero) :
    ∃! S : Nat, 1 ≤ S ∧ S ≤ 8 ∧
      (∀ s : Fin 8, s.val < S → active s = 1) ∧
      (∀ s : Fin 8, S ≤ s.val → active s = 0) := by
  have h0 : active 0 - 1 = Goldilocks.zero := h _ (by simp [shardActivationResiduals])
  have ha0 : active 0 = 1 := by
    have hz := congrArg Goldilocks.toZMod h0
    rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, gl_toZMod_zero] at hz
    exact (toZMod_eq_one_iff _).mp (sub_eq_zero.mp hz)
  have hbool : ∀ s : Fin 8, active s = 0 ∨ active s = 1 := fun s => by
    have hs : active s * (active s - 1) = Goldilocks.zero := by
      refine h _ ?_
      unfold shardActivationResiduals
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩))
    have hz := congrArg Goldilocks.toZMod hs
    rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, gl_toZMod_zero] at hz
    rcases mul_eq_zero.mp hz with h0' | h1'
    · exact Or.inl ((toZMod_eq_zero_iff _).mp h0')
    · exact Or.inr ((toZMod_eq_one_iff _).mp (sub_eq_zero.mp h1'))
  have hmono : ∀ s : Fin 7, active ⟨s.val + 1, by omega⟩ = 1 → active ⟨s.val, by omega⟩ = 1 := by
    intro s h1
    have hs : active ⟨s.val + 1, by omega⟩ * (1 - active ⟨s.val, by omega⟩) = Goldilocks.zero := by
      refine h _ ?_
      unfold shardActivationResiduals
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩))
    have hz := congrArg Goldilocks.toZMod hs
    rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, gl_toZMod_zero,
      (toZMod_eq_one_iff _).mpr h1, one_mul] at hz
    exact (toZMod_eq_one_iff _).mp (sub_eq_zero.mp hz).symm
  have hdown : ∀ (a b : Fin 8), a.val ≤ b.val → active b = 1 → active a = 1 := by
    intro a b hab hb
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have heq : a = b := Fin.ext (by omega)
      rw [heq]; exact hb
    | succ d ih =>
      have hprev_lt : a.val + d < 7 := by omega
      let b' : Fin 8 := ⟨a.val + d, by omega⟩
      have hb_eq : b = ⟨b'.val + 1, by dsimp [b']; omega⟩ := Fin.ext (by dsimp [b']; omega)
      rw [hb_eq] at hb
      have hb'1 : active b' = 1 := hmono ⟨b'.val, by dsimp [b']; exact hprev_lt⟩ hb
      exact ih b' (by dsimp [b']; omega) hb'1 (by dsimp [b'])
  have hcount : ∃ S : Nat, 1 ≤ S ∧ S ≤ 8 ∧
      (∀ s : Fin 8, s.val < S → active s = 1) ∧
      (∀ s : Fin 8, S ≤ s.val → active s = 0) := by
    by_cases hall : ∀ s : Fin 8, active s = 1
    · exact ⟨8, by decide, le_refl 8, fun s _ => hall s, fun s hs => absurd s.isLt (by omega)⟩
    · push Not at hall
      have hex0 : ∃ n : Nat, n < 8 ∧ ∀ h : n < 8, active ⟨n, h⟩ = 0 := by
        rcases hall with ⟨s, hs⟩
        rcases hbool s with hs0 | hs1
        · exact ⟨s.val, s.isLt, fun _ => hs0⟩
        · exact absurd hs1 hs
      classical
      let S := Nat.find hex0
      have hS_spec := Nat.find_spec hex0
      have hS_lt8 : S < 8 := hS_spec.1
      have hS_zero : active ⟨S, hS_lt8⟩ = 0 := hS_spec.2 hS_lt8
      have hS_ge1 : 1 ≤ S := by
        by_contra h0'
        have hS0 : S = 0 := by omega
        have : active 0 = 0 := by simpa [hS0] using hS_zero
        have hne : (0 : Goldilocks) ≠ 1 := by
          intro heq
          have := congrArg Goldilocks.toZMod heq
          rw [Goldilocks.toZMod_zero, Goldilocks.toZMod_one] at this
          exact zero_ne_one this
        exact hne (this.symm.trans ha0)
      refine ⟨S, hS_ge1, le_of_lt hS_lt8, ?_, ?_⟩
      · intro s hs
        by_contra hne1
        rcases hbool s with hs0 | hs1
        · have hmin := Nat.find_min hex0 hs
          exact hmin ⟨s.isLt, fun _ => hs0⟩
        · exact hne1 hs1
      · intro s hs
        rcases hbool s with hs0 | hs1
        · exact hs0
        · have hS1 : active ⟨S, hS_lt8⟩ = 1 := hdown ⟨S, hS_lt8⟩ s hs hs1
          have hne : (0 : Goldilocks) ≠ 1 := by
            intro heq
            have := congrArg Goldilocks.toZMod heq
            rw [Goldilocks.toZMod_zero, Goldilocks.toZMod_one] at this
            exact zero_ne_one this
          exact absurd (hS_zero.symm.trans hS1) hne
  obtain ⟨S, hS1, hS8, hlt, hge⟩ := hcount
  refine ⟨S, ⟨hS1, hS8, hlt, hge⟩, ?_⟩
  intro S' ⟨_, hS'8, hlt', hge'⟩
  by_contra hne
  have hne01 : (0 : Goldilocks) ≠ 1 := by
    intro heq
    have := congrArg Goldilocks.toZMod heq
    rw [Goldilocks.toZMod_zero, Goldilocks.toZMod_one] at this
    exact zero_ne_one this
  rcases lt_or_gt_of_ne hne with hltS | hgtS
  · have h1 := hlt ⟨S', by omega⟩ hltS
    have h0' := hge' ⟨S', by omega⟩ (le_refl S')
    exact hne01 (h0'.symm.trans h1)
  · have h1 := hlt' ⟨S, by omega⟩ hgtS
    have h0' := hge ⟨S, by omega⟩ (le_refl S)
    exact hne01 (h0'.symm.trans h1)

private theorem add_assoc_comm_model {R : Type} [AddCommMonoid R] (a b c : R) :
    a + b + c = a + (b + c) := add_assoc a b c

/-- Exact equivalence between `Array.foldl` of shard residuals (as in `verifyBatchPinned`) and
the `crossShardLogupResidual` algebraic check over a contiguous `S`-shard prefix (`1 ≤ S ≤ 8`). -/
theorem crossShardLogup_eq_foldl {α : Type} (proofs : Array α) (res : α → GoldilocksExt5)
    (messagesAcc : GoldilocksExt5) (active : Fin 8 → Goldilocks) (slotRes : Fin 8 → GoldilocksExt5)
    (hS1 : 1 ≤ proofs.size) (hS8 : proofs.size ≤ 8)
    (hact_lt : ∀ s : Fin 8, s.val < proofs.size → active s = 1)
    (hact_ge : ∀ s : Fin 8, proofs.size ≤ s.val → active s = 0)
    (hslot : ∀ s : Fin 8, (hs : s.val < proofs.size) → slotRes s = res proofs[s.val]) :
    proofs.foldl (fun total p => total + res p) messagesAcc =
      crossShardLogupResidual messagesAcc (fun s => GoldilocksExt5.embed (active s)) slotRes := by
  apply toModel_injective
  have hfold_list : ∀ (l : List α) (init : GoldilocksExt5),
      GoldilocksExt5.toModel (l.foldl (fun total p => total + res p) init) =
        GoldilocksExt5.toModel init + (l.map (fun p => GoldilocksExt5.toModel (res p))).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, GoldilocksExt5.toModel_add]
      exact add_assoc_comm_model _ _ _
  rw [← Array.foldl_toList, hfold_list]
  have hterm : ∀ s : Fin 8,
      GoldilocksExt5.toModel (GoldilocksExt5.embed (active s) * slotRes s) =
        if h : s.val < proofs.size then GoldilocksExt5.toModel (res proofs[s.val]) else 0 := by
    intro s
    rw [GoldilocksExt5.toModel_mul, toModel_embed]
    by_cases hs : s.val < proofs.size
    · simp only [hs, ↓reduceDIte]
      rw [hact_lt s hs, hslot s hs, Goldilocks.toZMod_one]
      have h1 : Fp5Model.embed (1 : GoldilocksField) = (1 : Fp5Model) := rfl
      rw [h1, one_mul]
    · simp only [hs, ↓reduceDIte]
      rw [hact_ge s (by omega), Goldilocks.toZMod_zero]
      have h0 : Fp5Model.embed (0 : GoldilocksField) = (0 : Fp5Model) := rfl
      rw [h0, zero_mul]
  unfold crossShardLogupResidual
  simp only [GoldilocksExt5.toModel_add, hterm]
  have hls : proofs.toList = (List.finRange proofs.size).map (fun i => proofs[i.val]) := by
    apply List.ext_getElem
    · simp [Array.length_toList]
    · intro i hi1 _; simp
  rw [hls, List.map_map]
  have hS_cases : proofs.size = 1 ∨ proofs.size = 2 ∨ proofs.size = 3 ∨ proofs.size = 4 ∨
      proofs.size = 5 ∨ proofs.size = 6 ∨ proofs.size = 7 ∨ proofs.size = 8 := by omega
  rcases hS_cases with h | h | h | h | h | h | h | h <;>
    simp only [h, List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Function.comp_apply, Fin.val_cast, Fin.val_zero, Fin.val_succ,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, add_zero, add_assoc]

/-! ## 3. Executable `Hop 3` Binding & `TAG_PUB_IO` Recovery (`8` `u32`-Limb Tuples) -/

/-- Exact executable binding theorem for `verifyBoundHop3TransparentForProgWith`:
acceptance validates `cfg.isValid`, binds `root_0`, `hop3PubIoBytes`, `hop3SignedPubEntries`,
and invokes unmodified `Cryptix.CertiWHIR.verifyTransparentMultiWith`. -/
theorem verifyBoundHop3TransparentForProgWith_binds_root0_and_whir (H : WhirHashOracle)
    (cfg : CoreProgramConfig) (p : WhirParams)
    (innerVk claim : Digest64) (env : ByteArray)
    (h : verifyBoundHop3TransparentForProgWith H cfg p innerVk claim env = true) :
    p.mode = .transparent ∧ p.shapeValid = true ∧ p.numCols = 20 ∧ cfg.isValid = true ∧
    ∃ (airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      unpackAirEnvelope env .transparent = some (airSection, whirBody) ∧
      verifyAirSectionTransparentWith H p
        (hop3PubIoBytes innerVk claim) (hop3SignedPubEntries cfg innerVk claim) airSection = some outer ∧
      extractWhirRoot0 whirBody = some outer.root0 ∧
      Cryptix.CertiWHIR.verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody = true := by
  unfold verifyBoundHop3TransparentForProgWith at h
  rcases Option.isSome_iff_exists.mp h with ⟨_, hrun⟩
  by_cases hg : p.mode != .transparent || !p.shapeValid || p.numCols != 20 || !cfg.isValid
  · simp [hg] at hrun
  simp only [hg, Bool.false_eq_true, ↓reduceIte] at hrun
  rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨airSection, whirBody⟩, hunp, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨outer, hair, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨whirRoot0, hroot, hrun⟩
  by_cases hreq : whirRoot0 != outer.root0
  · simp [hreq] at hrun
  simp only [hreq, Bool.false_eq_true, ↓reduceIte] at hrun
  by_cases hwhir : !(Cryptix.CertiWHIR.verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody)
  · simp [hwhir] at hrun
  simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', ne_eq, not_or, Decidable.not_not] at hg hreq hwhir
  refine ⟨hg.1.1.1, by cases hs : p.shapeValid <;> simp_all, hg.1.2,
    by cases hc : cfg.isValid <;> simp_all,
    airSection, whirBody, outer, hunp, hair, ?_, ?_⟩
  · rw [hroot, hreq]
  · cases hw : Cryptix.CertiWHIR.verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody <;>
      simp_all

/-- Production §8.7 specialization of `verifyBoundHop3TransparentForProgWith_binds_root0_and_whir`,
pinned to `hop3Cdhz25ProdConfig` (`PROG_VERIFY_BATCH_V7`, `romLen = 24872`, `memSize = 36662`,
`romDigest64 = 59312cc7…`). -/
theorem verifyBoundHop3TransparentWith_binds_root0_and_whir (H : WhirHashOracle) (p : WhirParams)
    (innerVk claim : Digest64) (env : ByteArray)
    (h : verifyBoundHop3TransparentWith H p innerVk claim env = true) :
    p.mode = .transparent ∧ p.shapeValid = true ∧ p.numCols = 20 ∧
    ∃ (airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      unpackAirEnvelope env .transparent = some (airSection, whirBody) ∧
      verifyAirSectionTransparentWith H p
        (hop3PubIoBytes innerVk claim)
        (hop3SignedPubEntries hop3Cdhz25ProdConfig innerVk claim) airSection = some outer ∧
      extractWhirRoot0 whirBody = some outer.root0 ∧
      Cryptix.CertiWHIR.verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody = true := by
  have ⟨h1, h2, h3, _, rest⟩ :=
    verifyBoundHop3TransparentForProgWith_binds_root0_and_whir H
      hop3Cdhz25ProdConfig p innerVk claim env h
  exact ⟨h1, h2, h3, rest⟩

/-- **Exact `Hop 3` Public-Statement Recovery from `TAG_PUB_IO` LogUp Bus Balance:**
Whenever `Model.Balanced` holds on the `8` `u32`-limb `TAG_PUB_IO` tuples (`io_idx = 0..7`)
for witnessed `(wInnerVk, wClaim)` (`+1`) against public `(innerVk, claim)` (`-1`),
then `wInnerVk = innerVk ∧ wClaim = claim` unconditionally! -/
theorem hop3_pub_io_balance_implies_exact_digests
    (wInnerVk wClaim innerVk claim : Digest64)
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced
      (((hop3PubIoTuples wInnerVk wClaim).toList.map fun t =>
          ((1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) ++
       ((hop3PubIoTuples innerVk claim).toList.map fun t =>
          ((-1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)))) :
    wInnerVk = innerVk ∧ wClaim = claim := by
  have hbal4 : Cryptix.CertiFRI.Stark.Model.Balanced
      (((hop4PubIoTuples wInnerVk wClaim default).toList.map fun t =>
          ((1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) ++
       ((hop4PubIoTuples innerVk claim default).toList.map fun t =>
          ((-1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel))) := by
    intro q
    have hq := hbal q
    have h4w : (hop4PubIoTuples wInnerVk wClaim default).toList =
        (hop3PubIoTuples wInnerVk wClaim).toList ++ (digest64PubIoTuples 8 default).toList := by
      simp [hop4PubIoTuples, hop3PubIoTuples]
    have h4p : (hop4PubIoTuples innerVk claim default).toList =
        (hop3PubIoTuples innerVk claim).toList ++ (digest64PubIoTuples 8 default).toList := by
      simp [hop4PubIoTuples, hop3PubIoTuples]
    rw [h4w, h4p]
    simp only [List.map_append, List.filter_append, List.sum_append]
    have hcancel : ∀ (f : Fp5Model × List Fp5Model → Bool),
        (∀ t, f (1, t) = f (-1, t)) →
        ∀ (xs : List (List GoldilocksExt5)),
          (((xs.map fun t => ((1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)).filter f).map Prod.fst).sum +
          (((xs.map fun t => ((-1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)).filter f).map Prod.fst).sum = 0 := by
      intro f hf xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.map_cons, List.filter_cons, ← hf]
        cases f (1, (tagPubIo : Fp5Model) :: x.map GoldilocksExt5.toModel)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih
        · simp only [↓reduceIte, List.map_cons, List.sum_cons]
          linear_combination ih
    simp only [List.filter_append, List.map_append, List.sum_append] at hq
    have hsum : ∀ a b c d : Fp5Model, a + c = 0 → b + d = 0 → (a + b) + (c + d) = 0 := by
      intro a b c d h1 h2; linear_combination h1 + h2
    exact hsum _ _ _ _ hq (hcancel _ (fun _ => rfl) (digest64PubIoTuples 8 default).toList)
  have ⟨h1, h2, _⟩ := hop4_pub_io_balance_implies_exact_digests
    wInnerVk wClaim default innerVk claim default hbal4
  exact ⟨h1, h2⟩

/-! ## 4. Helium QC P2-1 Closure Theorem -/

/-- **Helium QC P2-1 (`CoreChipAir` v2 Dead `s_E` & `ConstExt5Lut(8)` Removal) Closure Theorem:**
1. Every macro-row satisfying `coreGlobalSelectorResiduals w = 0` pins `W[3][18]` (`selE w`) to `0`
   and sets `selT w = selTCore w` (closing the `CoreChipAir` `h_init + 24` `s_E` gadget surface!).
2. `tableLeaves` leaf `13` emits **ONLY** `-w[0][13] TAG_XOR(13)` (ZERO `ConstExt5Lut(8)` supply!). -/
theorem p2_1_coreChip_no_sE_no_constExt5Lut
    (w : MacroRow Goldilocks) (h : ∀ r ∈ coreGlobalSelectorResiduals w, r = Goldilocks.zero)
    (alphaLu betaBus : GoldilocksExt5) (xHi : Array GoldilocksExt5)
    (wExt : MacroRow GoldilocksExt5) :
    selE w = 0 ∧ selT w = selTCore w ∧
    (tableLeaves alphaLu betaBus xHi wExt)[13]! =
      leafOfOne alphaLu
        ⟨(wExt 0 13).neg, busFingerprint betaBus tagXor
          [(xorLutTriple xHi ⟨13, by decide⟩).1,
           (xorLutTriple xHi ⟨13, by decide⟩).2.1,
           (xorLutTriple xHi ⟨13, by decide⟩).2.2]⟩ := by
  have hp := Ext5AirSound.coreGlobalSelector_partition w h
  exact ⟨hp.1, hp.2.1, Hop4AirSound.tableLeaves_13 alphaLu betaBus xHi wExt⟩

/-! ## 5. Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3AirSound.hop3Cdhz25ProdConfig_valid' does not depend on any axioms -/
#guard_msgs in
#print axioms hop3Cdhz25ProdConfig_valid

/--
info: 'Cryptix.CertiWHIR.Exec.Hop3AirSound.meetsCdhz25FloorHop3_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms meetsCdhz25FloorHop3_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop3AirSound.shardActivationResiduals_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shardActivationResiduals_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop3AirSound.verifyBoundHop3TransparentWith_binds_root0_and_whir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyBoundHop3TransparentWith_binds_root0_and_whir

/--
info: 'Cryptix.CertiWHIR.Exec.Hop3AirSound.hop3_pub_io_balance_implies_exact_digests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop3_pub_io_balance_implies_exact_digests

/--
info: 'Cryptix.CertiWHIR.Exec.Hop3AirSound.p2_1_coreChip_no_sE_no_constExt5Lut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms p2_1_coreChip_no_sE_no_constExt5Lut

end Cryptix.CertiWHIR.Exec.Hop3AirSound
