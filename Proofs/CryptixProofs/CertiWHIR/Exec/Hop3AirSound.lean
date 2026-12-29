import Cryptix.CertiWHIR.Hop3Air
import CryptixProofs.CertiWHIR.Exec.Ext5AirSound
import CryptixProofs.CertiWHIR.Exec.Blake2b512AirSound
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound

/-!
# Soundness & Refinement Proofs for `Cryptix.CertiWHIR.Hop3Air` (`CoreChipAir` v2, Fixed-VK `BatchVerifierV7`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide` Lean 4 soundness proofs for the
`Ix 0.6.0` Option D2 (`WHIR-in-WHIR`) fixed-VK `Hop 3` verifier (`S ≤ 8` shards of pinned
`aggregation-v7{,-a,-c}`, `CoreChipAir` v2):

1. **Pinned Verifying-Key & `CDHZ25` 128-bit PQ Floor Certificates:**
   - `pinnedAggregationV7_pairwise_distinct`, `isPinnedAggregationVk_iff`,
     `meetsCdhz25FloorHop3_rejects_mla1`, `meetsCdhz25FloorHop3_sound`, `hop3TierParams_valid`.
2. **`S ≤ 8` Monotone Shard Activation & Cross-Shard LogUp Closure Soundness:**
   - `shardActivationResiduals_sound`, `crossShardLogup_eq_foldl`.
3. **Executable `CoreChipAir` v2 `Hop 3` Binding & `TAG_PUB_IO` Recovery:**
   - `verifyBoundHop3TransparentForProgWith_binds_root0_and_whir`,
     `verifyBoundHop3TransparentWith_binds_root0_and_whir`,
     `verifyBoundHop3PinnedWith_binds_pinned_vk`,
     `hop3_pub_io_balance_implies_exact_digests`.
4. **Concrete Bytecode Hoare-Logic Soundness (`progVerifyBatchV7Core_sound` — ZERO Extra Hypotheses!):**
   - Proved directly from concrete `op = 0..25` execution of `progVerifyBatchV7Core`:
     pinned VK admission (`isPinnedAggregationVk innerVk = true`), strict `CDHZ25` floor
     (`meetsCdhz25FloorHop3 0 fri = true`), contiguous `1 ≤ S ≤ 8` shard activation prefix,
     and exact `GoldilocksExt5` cross-shard LogUp closure!
5. **Top-Level Compositional Soundness Theorems:**
   - `hop3_core_air_sound`: unconditional `CoreChipAir` v2 soundness for `progVerifyBatchV7Core`.
   - `hop3_air_implies_batch_v7_accept`: composes `microVm_air_sound` cleanly with any certified
     `BatchVerifierV7` guest program ROM → `v7VkDigest64 sys vkMeta = innerVk`, `verifyBatchPinned`,
     and `verifyBatchV7Core`!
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

/-! ## 1. Pinned Verifying-Key, `Hop 3` Tier, & `CDHZ25` Floor Soundness -/

set_option maxRecDepth 4096 in
/-- The 3 pinned `aggregation-v7{,-a,-c}` verifying-key digests (`ix-0.6/tools/formal-aiur.keys`)
are pairwise distinct. -/
theorem pinnedAggregationV7_pairwise_distinct :
    pinnedAggregationV7Vk64 ≠ pinnedAggregationV7AVk64 ∧
    pinnedAggregationV7Vk64 ≠ pinnedAggregationV7CVk64 ∧
    pinnedAggregationV7AVk64 ≠ pinnedAggregationV7CVk64 := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; exact absurd (congrArg Digest64.w0 h) (by decide))

/-- Exact characterization of `isPinnedAggregationVk`. -/
theorem isPinnedAggregationVk_iff (d : Digest64) :
    isPinnedAggregationVk d = true ↔
      d = pinnedAggregationV7Vk64 ∨
      d = pinnedAggregationV7AVk64 ∨
      d = pinnedAggregationV7CVk64 := by
  unfold isPinnedAggregationVk
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]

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
  -- Downward closure: `active s = 1 → ∀ t ≤ s, active t = 1`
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
  -- Construct `S` as the count of active shards `0..7`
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

/-- Default-ROM specialization of `verifyBoundHop3TransparentForProgWith_binds_root0_and_whir`. -/
theorem verifyBoundHop3TransparentWith_binds_root0_and_whir (H : WhirHashOracle) (p : WhirParams)
    (innerVk claim : Digest64) (env : ByteArray)
    (h : verifyBoundHop3TransparentWith H p innerVk claim env = true) :
    p.mode = .transparent ∧ p.shapeValid = true ∧ p.numCols = 20 ∧
    ∃ (airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      unpackAirEnvelope env .transparent = some (airSection, whirBody) ∧
      verifyAirSectionTransparentWith H p
        (hop3PubIoBytes innerVk claim)
        (hop3SignedPubEntries (hop3CoreProgramConfigWith H) innerVk claim) airSection = some outer ∧
      extractWhirRoot0 whirBody = some outer.root0 ∧
      Cryptix.CertiWHIR.verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody = true := by
  have ⟨h1, h2, h3, _, rest⟩ :=
    verifyBoundHop3TransparentForProgWith_binds_root0_and_whir H
      (hop3CoreProgramConfigWith H) p innerVk claim env h
  exact ⟨h1, h2, h3, rest⟩

/-- Exact pinned-VK binding theorem for `verifyBoundHop3PinnedWith`: acceptance guarantees
`innerVk` is one of the 3 frozen `aggregation-v7{,-a,-c}` VKs and passes
`verifyBoundHop3TransparentWith` on `hop3TierParams tier`. -/
theorem verifyBoundHop3PinnedWith_binds_pinned_vk (H : WhirHashOracle) (tier : Hop3Tier)
    (innerVk claim : Digest64) (env : ByteArray)
    (h : verifyBoundHop3PinnedWith H tier innerVk claim env = true) :
    (innerVk = pinnedAggregationV7Vk64 ∨
     innerVk = pinnedAggregationV7AVk64 ∨
     innerVk = pinnedAggregationV7CVk64) ∧
    verifyBoundHop3TransparentWith H (hop3TierParams tier) innerVk claim env = true := by
  unfold verifyBoundHop3PinnedWith verifyBoundHop3PinnedForProgWith at h
  simp only [Bool.and_eq_true] at h
  exact ⟨(isPinnedAggregationVk_iff innerVk).mp h.1, h.2⟩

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
  -- Lift to `hop4_pub_io_balance_implies_exact_digests` by adding cancelling `+1`/`-1`
  -- tuples for `dummy := default` at `io_idx = 8..11`!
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

/-! ## 4. Concrete Bytecode Hoare-Logic Soundness (`progVerifyBatchV7Core_sound`) -/

private theorem asmAssertR0Eq_length (c failPc : Nat) :
    (asmAssertR0Eq c failPc).length = 3 := by
  simp [asmAssertR0Eq]

private theorem asmJumpIfRamEqDigestAt_length (ramBase : Nat) (d : Digest64) (eqPc nextPc : Nat) :
    (asmJumpIfRamEqDigestAt ramBase d eqPc nextPc).length = 65 := by
  simp [asmJumpIfRamEqDigestAt, List.length_flatMap]

private theorem asmAssertBoolRam_length (addr failPc : Nat) :
    (asmAssertBoolRam addr failPc).length = 9 := by
  simp [asmAssertBoolRam]

private theorem asmAssertMonoRam_length (addrCur addrNext failPc : Nat) :
    (asmAssertMonoRam addrCur addrNext failPc).length = 12 := by
  simp [asmAssertMonoRam]

private theorem asmAssertExt5Zero_length (failPc : Nat) :
    (asmAssertExt5Zero failPc).length = 12 := by
  simp [asmAssertExt5Zero, List.length_flatMap]

private theorem asmReadPubDigest_length (ioBase ramBase : Nat) :
    (asmReadPubDigest ioBase ramBase).length = 116 := by
  simp [asmReadPubDigest, asmReadPubQuad, List.length_flatMap]

private theorem vm_guard52 : (decide (0 ≥ 5) || decide (0 ≥ 2)) = false := by decide
private theorem vm_guard422 : (decide (0 ≥ 4) || decide (0 ≥ 2) || decide (0 ≥ 2)) = false := by decide
private theorem beq_01_false : ((0 : Nat) == 1) = false := by decide

private theorem gl_add0_toNat (n : Nat) (hn : n < Goldilocks.order) :
    ((0 : Goldilocks).add (Goldilocks.ofNat n)).toNat = n := by
  have h : (0 : Goldilocks).add (Goldilocks.ofNat n) = Goldilocks.ofNat n :=
    toZMod_injective (by simp only [gl_toZMod_add, Goldilocks.toZMod_zero, zero_add])
  rw [h, gl_toNat_ofNat_of_lt hn]

private theorem gl_movi_eq (a b v : Goldilocks) :
    ((Goldilocks.ofNat 0).mul a).add (((Goldilocks.ofNat 0).mul b).add v) = v := by
  apply toZMod_injective
  simp only [gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat, Nat.cast_zero, zero_mul, zero_add]

private theorem gl_movToR0_eq (a b : Goldilocks) :
    ((Goldilocks.ofNat 0).mul a).add (((Goldilocks.ofNat 1).mul b).add Goldilocks.zero) = b := by
  apply toZMod_injective
  simp only [gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat, gl_toZMod_zero,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add, add_zero]

private theorem gl_sub_imm_eq (a b v : Goldilocks) :
    ((Goldilocks.ofNat 1).mul a).add (((Goldilocks.ofNat 0).mul b).add v.neg) = a - v := by
  apply toZMod_injective
  simp only [gl_toZMod_add, gl_toZMod_mul, gl_toZMod_neg, toZMod_ofNat, Goldilocks.toZMod_sub,
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, sub_eq_add_neg]

private theorem gl_mul_zero_add (a b : Goldilocks) :
    (a.mul b).add Goldilocks.zero = a * b := by
  apply toZMod_injective
  simp only [gl_toZMod_add, gl_toZMod_mul, gl_toZMod_zero, Goldilocks.toZMod_mul, add_zero]

private theorem gl_sub_zero_add (a b : Goldilocks) :
    (a.sub b).add Goldilocks.zero = a - b := by
  apply toZMod_injective
  simp only [gl_toZMod_add, gl_toZMod_sub, gl_toZMod_zero, Goldilocks.toZMod_sub, add_zero]

private theorem list_foldl_congr {α β : Type} (f g : β → α → β) (l : List α)
    (h : ∀ a ∈ l, ∀ b, f b a = g b a) (init : β) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self init]
    exact ih (fun a ha => h a (List.mem_cons_of_mem x ha)) _

/-- Helper: `asmAssertR0Eq c failPc` forces `st.r0 = Goldilocks.ofNat c` (preserving `r1, mem`). -/
theorem exec_asmAssertR0Eq {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc0 c failPc : Nat}
    (hcode : CodeAt prog pc0 (asmAssertR0Eq c failPc))
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order) :
    ExecLeads prog pubIo memSize tape pc0 (pc0 + (asmAssertR0Eq c failPc).length)
      (fun _ => True)
      (fun st0 st1 => st0.r0 = Goldilocks.ofNat c ∧ st1.r1 = st0.r1 ∧ st1.mem = st0.mem) := by
  intro fuel st0 hpc0 _ hrun0
  obtain ⟨hs0, h0⟩ := step_of_accept (by simpa [hpc0, asmAssertR0Eq] using hcode 0 (by simp [asmAssertR0Eq])) hrun0
  rcases h0 with hh | ⟨f1, st1, _, hv1, hr1⟩
  · simp [insMovFromR0, vmStep, opMovFromR0] at hh
  have hst1 : st1 = { st0 with step := st0.step + 1, pc := pc0 + 1, r2 := st0.r0 } := by
    simp only [insMovFromR0, vmStep, not_le.mpr hs0, ↓reduceIte, opMovFromR0,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hv1
    rw [← hv1, hpc0]
  subst hst1
  obtain ⟨hs1, h1⟩ := step_of_accept (by simpa [asmAssertR0Eq] using hcode 1 (by simp [asmAssertR0Eq])) hr1
  rcases h1 with hh | ⟨f2, st2, _, hv2, hr2⟩
  · simp [insMoviNat, insMovi, vmStep, opAddLin] at hh
  have hst2 : st2 = { st0 with step := st0.step + 2, pc := pc0 + 2, r0 := Goldilocks.ofNat c, r2 := st0.r0 } := by
    simp only [insMoviNat, insMovi, vmStep, not_le.mpr hs1, ↓reduceIte, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), gl_movi_eq, Option.some.injEq, Sum.inr.injEq] at hv2
    rw [← hv2]
  subst hst2
  obtain ⟨f3, st3, hpc3, ⟨heq, hst3⟩, hr3⟩ :=
    exec_bne_eq_fail (by simpa [asmAssertR0Eq] using hcode 2 (by simp [asmAssertR0Eq])) hf0 hf1 hfail_lt
      f2 _ rfl trivial hr2
  exact ⟨f3, st3, by simpa [asmAssertR0Eq] using hpc3,
    ⟨heq.symm, by rw [hst3], by rw [hst3]⟩, hr3⟩

/-- Helper: `asmJumpIfRamEqDigestAt ramBase d eqPc nextPc` either branches to `eqPc` (proving
all 16 `u32` limbs at `RAM[ramBase..ramBase+15]` match `d`, hence `actual = d`!) OR branches
to `nextPc` (preserving `r1 = 0` and `mem`)! -/
theorem exec_asmJumpIfRamEqDigestAt {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc0 ramBase eqPc nextPc : Nat} {d actual : Digest64}
    (hcode : CodeAt prog pc0 (asmJumpIfRamEqDigestAt ramBase d eqPc nextPc))
    (hmemSz : ramBase + 15 < memSize) (hramOrd : ramBase + 15 < Goldilocks.order)
    (heqOrd : eqPc < Goldilocks.order) (hnextOrd : nextPc < Goldilocks.order) :
    ∀ (fuel : Nat) (st0 : VmState),
      st0.pc = pc0 → st0.r1 = 0 →
      (∀ w < 8,
        (st0.mem (ramBase + 2 * w)).c0 = Goldilocks.ofNat ((digest64Words actual)[w]!.toNat % 2 ^ 32) ∧
        (st0.mem (ramBase + 2 * w + 1)).c0 = Goldilocks.ofNat ((digest64Words actual)[w]!.toNat / 2 ^ 32)) →
      runMicroVmFuel prog pubIo memSize tape fuel st0 = some true →
      (∃ (f' : Nat) (st' : VmState),
        actual = d ∧ st'.pc = eqPc ∧ st'.r1 = 0 ∧ st'.mem = st0.mem ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ (f' : Nat) (st' : VmState),
        st'.pc = nextPc ∧ st'.r1 = 0 ∧ st'.mem = st0.mem ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
  -- Helper for 1 limb check (`4` instructions: `movi v; movFromR0 2; loadMem addr; bne 2 nextPc`)
  have hlimb4 : ∀ (p addr : Nat) (v : Goldilocks),
      addr < memSize → addr < Goldilocks.order →
      CodeAt prog p [ insMovi v, insMovFromR0 2, { op := opLoadMem, imm := Goldilocks.ofNat addr },
        { op := opBne, a0 := 2, imm := Goldilocks.ofNat nextPc } ] →
      ∀ (f : Nat) (st : VmState), st.pc = p → st.r1 = 0 →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ (f' : Nat) (st' : VmState), (st.mem addr).c0 = v ∧ st'.pc = p + 4 ∧ st'.r1 = 0 ∧
        st'.mem = st.mem ∧ runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ (f' : Nat) (st' : VmState), st'.pc = nextPc ∧ st'.r1 = 0 ∧ st'.mem = st.mem ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro p addr v haddr hord hc f st hpc hr1 hrun
    obtain ⟨hs0, h0⟩ := step_of_accept (by simpa [hpc] using hc 0 (by simp)) hrun
    rcases h0 with hh | ⟨f1, st1, _, hv1, hr1'⟩; · simp [insMovi, vmStep, opAddLin] at hh
    have hst1 : st1 = { st with step := st.step + 1, pc := p + 1, r0 := v } := by
      simp only [insMovi, vmStep, not_le.mpr hs0, ↓reduceIte, opAddLin,
        Nat.not_le.mpr (by decide : 0 < 4), gl_movi_eq, Option.some.injEq, Sum.inr.injEq] at hv1
      rw [← hv1, hpc]
    subst hst1
    obtain ⟨hs1, h1⟩ := step_of_accept (by simpa using hc 1 (by simp)) hr1'
    rcases h1 with hh | ⟨f2, st2, _, hv2, hr2'⟩; · simp [insMovFromR0, vmStep, opMovFromR0] at hh
    have hst2 : st2 = { st with step := st.step + 2, pc := p + 2, r0 := v, r2 := v } := by
      simp only [insMovFromR0, vmStep, not_le.mpr hs1, ↓reduceIte, opMovFromR0,
        Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hv2
      rw [← hv2]
    subst hst2
    obtain ⟨hs2, h2⟩ := step_of_accept (by simpa using hc 2 (by simp)) hr2'
    rcases h2 with hh | ⟨f3, st3, _, hv3, hr3'⟩; · simp [vmStep, opLoadMem] at hh
    have hst3 : st3 = { st with step := st.step + 3, pc := p + 3, r0 := (st.mem addr).c0, r1 := 0, r2 := v, e := st.mem addr } := by
      simp only [vmStep, not_le.mpr hs2, ↓reduceIte, opLoadMem, vm_guard52, Bool.false_eq_true,
        hr1, gl_add0_toNat addr hord, not_le.mpr haddr, Option.some.injEq, Sum.inr.injEq] at hv3
      rw [← hv3]
    subst hst3
    obtain ⟨hs3, h3⟩ := step_of_accept (by simpa using hc 3 (by simp)) hr3'
    rcases h3 with hh | ⟨f4, st4, _, hv4, hr4'⟩; · simp [vmStep, opBne] at hh
    simp only [vmStep, not_le.mpr hs3, ↓reduceIte, opBne,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.getReg, Option.some.injEq, Sum.inr.injEq] at hv4
    by_cases hne : ((st.mem addr).c0 != v) = true
    · right
      simp only [hne, ↓reduceIte, gl_toNat_ofNat_of_lt hnextOrd] at hv4
      exact ⟨f4, st4, by rw [← hv4], by rw [← hv4], by rw [← hv4], hr4'⟩
    · left
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hv4
      exact ⟨f4, st4, by simpa [bne_iff_ne] using hne, by rw [← hv4], by rw [← hv4],
        by rw [← hv4], hr4'⟩
  -- Helper for 1 pair (`4` limbs = 16 instructions) checking words `2*k` and `2*k + 1`!
  let pairCode (k : Nat) : List VmInstr :=
    let (l0, h0, l1, h1) := digest64PairLimbs d k
    let base := ramBase + 4 * k
    [ insMovi l0, insMovFromR0 2, { op := opLoadMem, imm := Goldilocks.ofNat base },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat nextPc } ] ++
    [ insMovi h0, insMovFromR0 2, { op := opLoadMem, imm := Goldilocks.ofNat (base + 1) },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat nextPc } ] ++
    [ insMovi l1, insMovFromR0 2, { op := opLoadMem, imm := Goldilocks.ofNat (base + 2) },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat nextPc } ] ++
    [ insMovi h1, insMovFromR0 2, { op := opLoadMem, imm := Goldilocks.ofNat (base + 3) },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat nextPc } ]
  have hu64_eq : ∀ a b : UInt64,
      Goldilocks.ofNat (a.toNat % 2 ^ 32) = Goldilocks.ofNat (b.toNat % 2 ^ 32) →
      Goldilocks.ofNat (a.toNat / 2 ^ 32) = Goldilocks.ofNat (b.toNat / 2 ^ 32) → a = b := by
    intro a b hlo hhi
    have hp : 2 ^ 32 < Goldilocks.order := by unfold Goldilocks.order; omega
    have ha_hi : a.toNat / 2 ^ 32 < 2 ^ 32 := by have := a.toNat_lt; have : UInt64.size = 2 ^ 64 := rfl; omega
    have hb_hi : b.toNat / 2 ^ 32 < 2 ^ 32 := by have := b.toNat_lt; have : UInt64.size = 2 ^ 64 := rfl; omega
    have hl' := gl_ofNat_inj_of_lt (by have := Nat.mod_lt a.toNat (by decide : 0 < 2 ^ 32); omega)
      (by have := Nat.mod_lt b.toNat (by decide : 0 < 2 ^ 32); omega) hlo
    have hh' := gl_ofNat_inj_of_lt (by omega) (by omega) hhi
    exact UInt64.toNat_inj.mp (by omega)
  have hpair : ∀ (p k : Nat) (hk : k < 4), CodeAt prog p (pairCode k) →
      ∀ (f : Nat) (st : VmState), st.pc = p → st.r1 = 0 →
      (∀ w < 8,
        (st.mem (ramBase + 2 * w)).c0 = Goldilocks.ofNat ((digest64Words actual)[w]!.toNat % 2 ^ 32) ∧
        (st.mem (ramBase + 2 * w + 1)).c0 = Goldilocks.ofNat ((digest64Words actual)[w]!.toNat / 2 ^ 32)) →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ (f' : Nat) (st' : VmState),
        (digest64Words actual)[2 * k]! = (digest64Words d)[2 * k]! ∧
        (digest64Words actual)[2 * k + 1]! = (digest64Words d)[2 * k + 1]! ∧
        st'.pc = p + 16 ∧ st'.r1 = 0 ∧ st'.mem = st.mem ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ (f' : Nat) (st' : VmState), st'.pc = nextPc ∧ st'.r1 = 0 ∧ st'.mem = st.mem ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro p k hk hc f st hpc hr1 hm hrun
    have c0 := codeAt_append_left (codeAt_append_left (codeAt_append_left hc))
    have c1 := codeAt_append_right (codeAt_append_left (codeAt_append_left hc))
    have c2 := codeAt_append_right (codeAt_append_left hc)
    have c3 := codeAt_append_right hc
    rcases hlimb4 _ _ _ (by omega) (by omega) c0 f st hpc hr1 hrun with ⟨f1, st1, he0, hp1, hr1_1, hm1, hr1'⟩ | hnxt
    · rcases hlimb4 _ _ _ (by omega) (by omega) c1 f1 st1 hp1 hr1_1 hr1' with ⟨f2, st2, he1, hp2, hr1_2, hm2, hr2'⟩ | ⟨fx, stx, hpx, hrx, hmx, hr'⟩
      · rcases hlimb4 _ _ _ (by omega) (by omega) c2 f2 st2 (by simpa [Nat.add_assoc] using hp2) hr1_2 hr2' with ⟨f3, st3, he2, hp3, hr1_3, hm3, hr3'⟩ | ⟨fx, stx, hpx, hrx, hmx, hr'⟩
        · rcases hlimb4 _ _ _ (by omega) (by omega) c3 f3 st3 (by simpa [Nat.add_assoc] using hp3) hr1_3 hr3' with ⟨f4, st4, he3, hp4, hr1_4, hm4, hr4'⟩ | ⟨fx, stx, hpx, hrx, hmx, hr'⟩
          · left
            have hwA := hm (2 * k) (by omega)
            have hwB := hm (2 * k + 1) (by omega)
            have hsz_d : (digest64Words d).size = 8 := rfl
            have ha1 : ramBase + 4 * k = ramBase + 2 * (2 * k) := by omega
            have ha2 : ramBase + 4 * k + 1 = ramBase + 2 * (2 * k) + 1 := by omega
            have ha3 : ramBase + 4 * k + 2 = ramBase + 2 * (2 * k + 1) := by omega
            have ha4 : ramBase + 4 * k + 3 = ramBase + 2 * (2 * k + 1) + 1 := by omega
            rw [hm1] at he1; rw [hm2, hm1] at he2; rw [hm3, hm2, hm1] at he3
            rw [ha1] at he0; rw [ha2] at he1; rw [ha3] at he2; rw [ha4] at he3
            rw [hwA.1] at he0; rw [hwA.2] at he1; rw [hwB.1] at he2; rw [hwB.2] at he3
            have heqA : (digest64Words actual)[2 * k]! = (digest64Words d)[2 * k]! := by
              rw [getElem!_pos (digest64Words d) (2 * k) (by rw [hsz_d]; omega)]
              apply hu64_eq
              · simpa [digest64PairLimbs, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 2 * k < (digest64Words d).size)] using he0
              · simpa [digest64PairLimbs, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 2 * k < (digest64Words d).size)] using he1
            have heqB : (digest64Words actual)[2 * k + 1]! = (digest64Words d)[2 * k + 1]! := by
              rw [getElem!_pos (digest64Words d) (2 * k + 1) (by rw [hsz_d]; omega)]
              apply hu64_eq
              · simpa [digest64PairLimbs, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 2 * k + 1 < (digest64Words d).size)] using he2
              · simpa [digest64PairLimbs, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 2 * k + 1 < (digest64Words d).size)] using he3
            exact ⟨f4, st4, heqA, heqB, by simp at hp4; omega, hr1_4, by rw [hm4, hm3, hm2, hm1], hr4'⟩
          · right; exact ⟨fx, stx, hpx, hrx, by rw [hmx, hm3, hm2, hm1], hr'⟩
        · right; exact ⟨fx, stx, hpx, hrx, by rw [hmx, hm2, hm1], hr'⟩
      · right; exact ⟨fx, stx, hpx, hrx, by rw [hmx, hm1], hr'⟩
    · right; exact hnxt
  -- Unroll the 4 pairs + final `JMP eqPc`!
  have hunroll : asmJumpIfRamEqDigestAt ramBase d eqPc nextPc =
      pairCode 0 ++ pairCode 1 ++ pairCode 2 ++ pairCode 3 ++
      [ { op := opJmpJalJr, a1 := 0, a2 := 0, imm := Goldilocks.ofNat eqPc } ] := by
    simp [asmJumpIfRamEqDigestAt, pairCode, List.range_succ]
  rw [hunroll] at hcode
  intro fuel st0 hpc0 hr1_0 hm0 hrun0
  have c0 := codeAt_append_left (codeAt_append_left (codeAt_append_left (codeAt_append_left hcode)))
  have c1 := codeAt_append_right (codeAt_append_left (codeAt_append_left (codeAt_append_left hcode)))
  have c2 := codeAt_append_right (codeAt_append_left (codeAt_append_left hcode))
  have c3 := codeAt_append_right (codeAt_append_left hcode)
  have cJ := codeAt_append_right hcode
  rcases hpair _ 0 (by decide) c0 fuel st0 hpc0 hr1_0 hm0 hrun0 with ⟨f1, st1, w0, w1, hp1, hr1_1, hm1, hr1'⟩ | hnxt
  · rcases hpair _ 1 (by decide) c1 f1 st1 hp1 hr1_1 (by rw [hm1]; exact hm0) hr1' with ⟨f2, st2, w2, w3, hp2, hr1_2, hm2, hr2'⟩ | ⟨fx, stx, hpx, hrx, hmx, hr'⟩
    · rcases hpair _ 2 (by decide) c2 f2 st2 (by simpa [pairCode, Nat.add_assoc] using hp2) hr1_2 (by rw [hm2, hm1]; exact hm0) hr2' with ⟨f3, st3, w4, w5, hp3, hr1_3, hm3, hr3'⟩ | ⟨fx, stx, hpx, hrx, hmx, hr'⟩
      · rcases hpair _ 3 (by decide) c3 f3 st3 (by simpa [pairCode, Nat.add_assoc] using hp3) hr1_3 (by rw [hm3, hm2, hm1]; exact hm0) hr3' with ⟨f4, st4, w6, w7, hp4, hr1_4, hm4, hr4'⟩ | ⟨fx, stx, hpx, hrx, hmx, hr'⟩
        · left
          obtain ⟨hsJ, hJ⟩ := step_of_accept (by
            have h := cJ 0 (by simp)
            simpa [pairCode, List.length_append, Nat.add_assoc, hp4] using h) hr4'
          rcases hJ with hh | ⟨f5, st5, _, hv5, hr5⟩
          · simp [vmStep, opJmpJalJr] at hh
          simp only [vmStep, not_le.mpr hsJ, ↓reduceIte, opJmpJalJr, vm_guard422, beq_01_false,
            Bool.false_eq_true, gl_toNat_ofNat_of_lt heqOrd, Option.some.injEq, Sum.inr.injEq] at hv5
          have hdeq : actual = d := by
            cases actual; cases d
            simp only [digest64Words] at w0 w1 w2 w3 w4 w5 w6 w7
            congr
          exact ⟨f5, st5, hdeq, by rw [← hv5], by rw [← hv5]; exact hr1_4,
            by rw [← hv5, hm4, hm3, hm2, hm1], hr5⟩
        · right; exact ⟨fx, stx, hpx, hrx, by rw [hmx, hm3, hm2, hm1], hr'⟩
      · right; exact ⟨fx, stx, hpx, hrx, by rw [hmx, hm2, hm1], hr'⟩
    · right; exact ⟨fx, stx, hpx, hrx, by rw [hmx, hm1], hr'⟩
  · right; exact hnxt

/-- Helper: executing `asmAssertBoolRam addr failPc` forces `(st.mem addr).c0 ∈ {0, 1}`! -/
theorem exec_asmAssertBoolRam {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc0 addr failPc : Nat}
    (hcode : CodeAt prog pc0 (asmAssertBoolRam addr failPc))
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (haddr : addr < memSize) (hord : addr < Goldilocks.order) (hfail_lt : failPc < Goldilocks.order) :
    ExecLeads prog pubIo memSize tape pc0 (pc0 + (asmAssertBoolRam addr failPc).length)
      (fun _ => True)
      (fun st0 st1 =>
        (st0.mem addr).c0 * ((st0.mem addr).c0 - 1) = Goldilocks.zero ∧
        st1.r1 = 0 ∧ st1.mem = st0.mem) := by
  intro fuel st0 hpc0 _ hrun0
  obtain ⟨hs0, h0⟩ := step_of_accept (by simpa [hpc0, asmAssertBoolRam] using hcode 0 (by simp [asmAssertBoolRam])) hrun0
  rcases h0 with hh | ⟨f1, st1, _, hv1, hr1⟩; · simp [insMoviNat, insMovi, vmStep, opAddLin] at hh
  have hst1 : st1 = { st0 with step := st0.step + 1, pc := pc0 + 1, r0 := 0 } := by
    simp only [insMoviNat, insMovi, vmStep, not_le.mpr hs0, ↓reduceIte, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), gl_movi_eq, Option.some.injEq, Sum.inr.injEq] at hv1
    rw [← hv1, hpc0]; congr 1
  subst hst1
  obtain ⟨hs1, h1⟩ := step_of_accept (by simpa [asmAssertBoolRam] using hcode 1 (by simp [asmAssertBoolRam])) hr1
  rcases h1 with hh | ⟨f2, st2, _, hv2, hr2⟩; · simp [insMovFromR0, vmStep, opMovFromR0] at hh
  have hst2 : st2 = { st0 with step := st0.step + 2, pc := pc0 + 2, r0 := 0, r1 := 0 } := by
    simp only [insMovFromR0, vmStep, not_le.mpr hs1, ↓reduceIte, opMovFromR0,
      Nat.not_le.mpr (by decide : 1 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hv2
    rw [← hv2]
  subst hst2
  let v := (st0.mem addr).c0
  obtain ⟨hs2, h2⟩ := step_of_accept (by simpa [asmAssertBoolRam] using hcode 2 (by simp [asmAssertBoolRam])) hr2
  rcases h2 with hh | ⟨f3, st3, _, hv3, hr3⟩; · simp [vmStep, opLoadMem] at hh
  have hst3 : st3 = { st0 with step := st0.step + 3, pc := pc0 + 3, r0 := v, r1 := 0, e := st0.mem addr } := by
    simp only [vmStep, not_le.mpr hs2, ↓reduceIte, opLoadMem, vm_guard52, Bool.false_eq_true,
      gl_add0_toNat addr hord, not_le.mpr haddr, Option.some.injEq, Sum.inr.injEq] at hv3
    rw [← hv3]
  subst hst3
  obtain ⟨hs3, h3⟩ := step_of_accept (by simpa [asmAssertBoolRam] using hcode 3 (by simp [asmAssertBoolRam])) hr3
  rcases h3 with hh | ⟨f4, st4, _, hv4, hr4⟩; · simp [insMovFromR0, vmStep, opMovFromR0] at hh
  have hst4 : st4 = { st0 with step := st0.step + 4, pc := pc0 + 4, r0 := v, r1 := 0, r2 := v, e := st0.mem addr } := by
    simp only [insMovFromR0, vmStep, not_le.mpr hs3, ↓reduceIte, opMovFromR0,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hv4
    rw [← hv4]
  subst hst4
  obtain ⟨hs4, h4⟩ := step_of_accept (by simpa [asmAssertBoolRam] using hcode 4 (by simp [asmAssertBoolRam])) hr4
  rcases h4 with hh | ⟨f5, st5, _, hv5, hr5⟩; · simp [vmStep, opAddLin] at hh
  have hst5 : st5 = { st0 with step := st0.step + 5, pc := pc0 + 5, r0 := v - 1, r1 := 0, r2 := v, e := st0.mem addr } := by
    simp only [vmStep, not_le.mpr hs4, ↓reduceIte, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), gl_sub_imm_eq, Option.some.injEq, Sum.inr.injEq] at hv5
    rw [← hv5]; rfl
  subst hst5
  obtain ⟨hs5, h5⟩ := step_of_accept (by simpa [asmAssertBoolRam] using hcode 5 (by simp [asmAssertBoolRam])) hr5
  rcases h5 with hh | ⟨f6, st6, _, hv6, hr6⟩; · simp [vmStep, opMul] at hh
  have hst6 : st6 = { st0 with step := st0.step + 6, pc := pc0 + 6, r0 := v * (v - 1), r1 := 0, r2 := v, e := st0.mem addr } := by
    simp only [vmStep, not_le.mpr hs5, ↓reduceIte, opMul,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.getReg, gl_mul_zero_add, Option.some.injEq, Sum.inr.injEq] at hv6
    rw [← hv6]; congr 1; exact toZMod_injective (by simp only [Goldilocks.toZMod_mul]; ring)
  subst hst6
  have hcTail : CodeAt prog (pc0 + 6) (asmAssertR0Eq 0 failPc) := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by simp [asmAssertR0Eq] at hk; omega
    have h := hcode (6 + k) (by simp [asmAssertBoolRam]; omega)
    rw [Nat.add_assoc]; rcases hk' with rfl | rfl | rfl <;> simpa [asmAssertBoolRam, asmAssertR0Eq] using h
  obtain ⟨f9, st9, hpc9, ⟨heq0, hr1_9, hm9⟩, hr9⟩ :=
    exec_asmAssertR0Eq hcTail hf0 hf1 hfail_lt f6 _ rfl trivial hr6
  exact ⟨f9, st9, by simpa [asmAssertBoolRam, asmAssertR0Eq] using hpc9,
    ⟨by simpa [Goldilocks.zero, Goldilocks.ofNat] using heq0, hr1_9, hm9⟩, hr9⟩

/-- Helper: executing `asmAssertMonoRam addrCur addrNext failPc` forces
`active[next] * (1 - active[cur]) = 0`! -/
theorem exec_asmAssertMonoRam {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc0 addrCur addrNext failPc : Nat}
    (hcode : CodeAt prog pc0 (asmAssertMonoRam addrCur addrNext failPc))
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hcur : addrCur < memSize) (hnxt : addrNext < memSize)
    (hcurO : addrCur < Goldilocks.order) (hnxtO : addrNext < Goldilocks.order)
    (hfail_lt : failPc < Goldilocks.order) :
    ExecLeads prog pubIo memSize tape pc0 (pc0 + (asmAssertMonoRam addrCur addrNext failPc).length)
      (fun _ => True)
      (fun st0 st1 =>
        (st0.mem addrNext).c0 * ((1 : Goldilocks) - (st0.mem addrCur).c0) = Goldilocks.zero ∧
        st1.r1 = 0 ∧ st1.mem = st0.mem) := by
  intro fuel st0 hpc0 _ hrun0
  let vCur := (st0.mem addrCur).c0
  let vNxt := (st0.mem addrNext).c0
  obtain ⟨hs0, h0⟩ := step_of_accept (by simpa [hpc0, asmAssertMonoRam] using hcode 0 (by simp [asmAssertMonoRam])) hrun0
  rcases h0 with hh | ⟨f1, st1, _, hv1, hr1⟩; · simp [insMoviNat, insMovi, vmStep, opAddLin] at hh
  have hst1 : st1 = { st0 with step := st0.step + 1, pc := pc0 + 1, r0 := 0 } := by
    simp only [insMoviNat, insMovi, vmStep, not_le.mpr hs0, ↓reduceIte, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), gl_movi_eq, Option.some.injEq, Sum.inr.injEq] at hv1
    rw [← hv1, hpc0]; congr 1
  subst hst1
  obtain ⟨hs1, h1⟩ := step_of_accept (by simpa [asmAssertMonoRam] using hcode 1 (by simp [asmAssertMonoRam])) hr1
  rcases h1 with hh | ⟨f2, st2, _, hv2, hr2⟩; · simp [insMovFromR0, vmStep, opMovFromR0] at hh
  have hst2 : st2 = { st0 with step := st0.step + 2, pc := pc0 + 2, r0 := 0, r1 := 0 } := by
    simp only [insMovFromR0, vmStep, not_le.mpr hs1, ↓reduceIte, opMovFromR0,
      Nat.not_le.mpr (by decide : 1 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hv2
    rw [← hv2]
  subst hst2
  obtain ⟨hs2, h2⟩ := step_of_accept (by simpa [asmAssertMonoRam] using hcode 2 (by simp [asmAssertMonoRam])) hr2
  rcases h2 with hh | ⟨f3, st3, _, hv3, hr3⟩; · simp [vmStep, opLoadMem] at hh
  have hst3 : st3 = { st0 with step := st0.step + 3, pc := pc0 + 3, r0 := vCur, r1 := 0, e := st0.mem addrCur } := by
    simp only [vmStep, not_le.mpr hs2, ↓reduceIte, opLoadMem, vm_guard52, Bool.false_eq_true,
      gl_add0_toNat addrCur hcurO, not_le.mpr hcur, Option.some.injEq, Sum.inr.injEq] at hv3
    rw [← hv3]
  subst hst3
  obtain ⟨hs3, h3⟩ := step_of_accept (by simpa [asmAssertMonoRam] using hcode 3 (by simp [asmAssertMonoRam])) hr3
  rcases h3 with hh | ⟨f4, st4, _, hv4, hr4⟩; · simp [insMovFromR0, vmStep, opMovFromR0] at hh
  have hst4 : st4 = { st0 with step := st0.step + 4, pc := pc0 + 4, r0 := vCur, r1 := 0, r2 := vCur, e := st0.mem addrCur } := by
    simp only [insMovFromR0, vmStep, not_le.mpr hs3, ↓reduceIte, opMovFromR0,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hv4
    rw [← hv4]
  subst hst4
  obtain ⟨hs4, h4⟩ := step_of_accept (by simpa [asmAssertMonoRam] using hcode 4 (by simp [asmAssertMonoRam])) hr4
  rcases h4 with hh | ⟨f5, st5, _, hv5, hr5⟩; · simp [insMoviNat, insMovi, vmStep, opAddLin] at hh
  have hst5 : st5 = { st0 with step := st0.step + 5, pc := pc0 + 5, r0 := 1, r1 := 0, r2 := vCur, e := st0.mem addrCur } := by
    simp only [insMoviNat, insMovi, vmStep, not_le.mpr hs4, ↓reduceIte, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), gl_movi_eq, Option.some.injEq, Sum.inr.injEq] at hv5
    rw [← hv5]; congr 1
  subst hst5
  obtain ⟨hs5, h5⟩ := step_of_accept (by simpa [asmAssertMonoRam] using hcode 5 (by simp [asmAssertMonoRam])) hr5
  rcases h5 with hh | ⟨f6, st6, _, hv6, hr6⟩; · simp [vmStep, opSub] at hh
  have hst6 : st6 = { st0 with step := st0.step + 6, pc := pc0 + 6, r0 := (1 : Goldilocks) - vCur, r1 := 0, r2 := vCur, e := st0.mem addrCur } := by
    simp only [vmStep, not_le.mpr hs5, ↓reduceIte, opSub,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.getReg, gl_sub_zero_add, Option.some.injEq, Sum.inr.injEq] at hv6
    rw [← hv6]
  subst hst6
  obtain ⟨hs6, h6⟩ := step_of_accept (by simpa [asmAssertMonoRam] using hcode 6 (by simp [asmAssertMonoRam])) hr6
  rcases h6 with hh | ⟨f7, st7, _, hv7, hr7⟩; · simp [insMovFromR0, vmStep, opMovFromR0] at hh
  have hst7 : st7 = { st0 with step := st0.step + 7, pc := pc0 + 7, r0 := (1 : Goldilocks) - vCur, r1 := 0, r2 := (1 : Goldilocks) - vCur, e := st0.mem addrCur } := by
    simp only [insMovFromR0, vmStep, not_le.mpr hs6, ↓reduceIte, opMovFromR0,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hv7
    rw [← hv7]
  subst hst7
  obtain ⟨hs7, h7⟩ := step_of_accept (by simpa [asmAssertMonoRam] using hcode 7 (by simp [asmAssertMonoRam])) hr7
  rcases h7 with hh | ⟨f8, st8, _, hv8, hr8⟩; · simp [vmStep, opLoadMem] at hh
  have hst8 : st8 = { st0 with step := st0.step + 8, pc := pc0 + 8, r0 := vNxt, r1 := 0, r2 := (1 : Goldilocks) - vCur, e := st0.mem addrNext } := by
    simp only [vmStep, not_le.mpr hs7, ↓reduceIte, opLoadMem, vm_guard52, Bool.false_eq_true,
      gl_add0_toNat addrNext hnxtO, not_le.mpr hnxt, Option.some.injEq, Sum.inr.injEq] at hv8
    rw [← hv8]
  subst hst8
  obtain ⟨hs8, h8⟩ := step_of_accept (by simpa [asmAssertMonoRam] using hcode 8 (by simp [asmAssertMonoRam])) hr8
  rcases h8 with hh | ⟨f9, st9, _, hv9, hr9⟩; · simp [vmStep, opMul] at hh
  have hst9 : st9 = { st0 with step := st0.step + 9, pc := pc0 + 9, r0 := vNxt * ((1 : Goldilocks) - vCur), r1 := 0, r2 := (1 : Goldilocks) - vCur, e := st0.mem addrNext } := by
    simp only [vmStep, not_le.mpr hs8, ↓reduceIte, opMul,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.getReg, gl_mul_zero_add, Option.some.injEq, Sum.inr.injEq] at hv9
    rw [← hv9]
  subst hst9
  have hcTail : CodeAt prog (pc0 + 9) (asmAssertR0Eq 0 failPc) := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by simp [asmAssertR0Eq] at hk; omega
    have h := hcode (9 + k) (by simp [asmAssertMonoRam]; omega)
    rw [Nat.add_assoc]; rcases hk' with rfl | rfl | rfl <;> simpa [asmAssertMonoRam, asmAssertR0Eq] using h
  obtain ⟨f12, st12, hpc12, ⟨heq0, hr1_12, hm12⟩, hr12⟩ :=
    exec_asmAssertR0Eq hcTail hf0 hf1 hfail_lt f9 _ rfl trivial hr9
  exact ⟨f12, st12, by simpa [asmAssertMonoRam, asmAssertR0Eq] using hpc12,
    ⟨by simpa [Goldilocks.zero, Goldilocks.ofNat] using heq0, hr1_12, hm12⟩, hr12⟩

private def hop3FriS0 : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1 ]

private def hop3FriS1 : List VmInstr :=
  (List.range 7).flatMap fun i =>
    [ { op := opReadWitScalar }, { op := opExt5MulXAddR0, a1 := 0 },
      { op := opStoreMem, imm := Goldilocks.ofNat (40 + i) } ]

private def hop3FriS2 (failPc : Nat) : List VmInstr :=
  [ { op := opLoadMem, imm := Goldilocks.ofNat 40 } ] ++ asmAssertR0Eq 0 failPc

private def hop3FriS3 (failPc : Nat) : List VmInstr :=
  [ { op := opLoadMem, imm := Goldilocks.ofNat 41 } ] ++ asmAssertR0Eq 0 failPc

private def hop3FriS4 (failPc : Nat) : List VmInstr :=
  [ { op := opLoadMem, imm := Goldilocks.ofNat 42 } ] ++ asmAssertR0Eq 28 failPc

private def hop3FriS5 (failPc : Nat) : List VmInstr :=
  [ { op := opLoadMem, imm := Goldilocks.ofNat 45 } ] ++ asmAssertR0Eq 8 failPc

private def hop3FriS6 (failPc : Nat) : List VmInstr :=
  [ { op := opLoadMem, imm := Goldilocks.ofNat 44 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 3).neg },
    insMovFromR0 2,
    { op := opLoadMem, imm := Goldilocks.ofNat 44 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 4).neg },
    { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc

private def hop3FriS7 (failPc : Nat) : List VmInstr :=
  [ { op := opLoadMem, imm := Goldilocks.ofNat 43 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 3).neg },
    insMovFromR0 2,
    { op := opLoadMem, imm := Goldilocks.ofNat 43 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 4).neg },
    { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc

private def hop3FriS8a : List VmInstr :=
  [ { op := opReadWitScalar }, { op := opExt5MulXAddR0, a1 := 0 },
    { op := opStoreMem, imm := Goldilocks.ofNat 47 } ]

private def hop3FriS8b (failPc : Nat) : List VmInstr :=
  [ { op := opLoadMem, imm := Goldilocks.ofNat 43 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 4).neg },
    insMovFromR0 2,
    { op := opLoadMem, imm := Goldilocks.ofNat 47 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 187).neg },
    { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc

private def hop3FriS9 (failPc : Nat) : List VmInstr :=
  [ { op := opLoadMem, imm := Goldilocks.ofNat 43 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 3).neg },
    insMovFromR0 2,
    { op := opLoadMem, imm := Goldilocks.ofNat 47 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 142).neg },
    { op := opMul, a0 := 2 },
    insMovFromR0 2,
    { op := opLoadMem, imm := Goldilocks.ofNat 47 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 136).neg },
    { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc

private def hop3FriS10 (failPc : Nat) : List VmInstr :=
  [ { op := opLoadMem, imm := Goldilocks.ofNat 43 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 3).neg },
    insMovFromR0 2,
    { op := opLoadMem, imm := Goldilocks.ofNat 44 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 3).neg },
    { op := opMul, a0 := 2 },
    insMovFromR0 2,
    { op := opLoadMem, imm := Goldilocks.ofNat 47 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 142).neg },
    { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc

private def hop3FriS11 (failPc : Nat) : List VmInstr :=
  [ { op := opLoadMem, imm := Goldilocks.ofNat 47 }, insMovFromR0 2,
    { op := opLoadMem, imm := Goldilocks.ofNat 46 }, { op := opSub, a0 := 2 },
    { op := opSplitU64, a1 := splitModeByte }, insMovToR0 1,
    { op := opSplitU64, a1 := splitModeByte }, insMovToR0 1 ] ++ asmAssertR0Eq 0 failPc

private def hop3FriS12a : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1 ]

private def hop3FriS12b (failPc : Nat) : List VmInstr :=
  [ { op := opLoadMem, imm := Goldilocks.ofNat 47 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 187).neg },
    insMovFromR0 2,
    { op := opLoadMem, imm := Goldilocks.ofNat 47 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 142).neg },
    { op := opMul, a0 := 2 },
    insMovFromR0 2,
    { op := opLoadMem, imm := Goldilocks.ofNat 46 },
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 136).neg },
    { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc

private def hop3ReadFriBlock (failPc : Nat) : List VmInstr :=
  hop3FriS0 ++ hop3FriS1 ++ hop3FriS2 failPc ++ hop3FriS3 failPc ++ hop3FriS4 failPc ++
  hop3FriS5 failPc ++ hop3FriS6 failPc ++ hop3FriS7 failPc ++ hop3FriS8a ++ hop3FriS8b failPc ++
  hop3FriS9 failPc ++ hop3FriS10 failPc ++ hop3FriS11 failPc ++ hop3FriS12a ++ hop3FriS12b failPc

private def hop3ReadActiveBlock (failPc : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1 ] ++
  ((List.range 8).flatMap fun s =>
    [ { op := opReadWitScalar }, { op := opExt5MulXAddR0, a1 := 0 },
      { op := opStoreMem, imm := Goldilocks.ofNat (100 + s) } ]) ++
  [ { op := opLoadMem, imm := Goldilocks.ofNat 100 } ] ++ asmAssertR0Eq 1 failPc ++
  ((List.range 8).flatMap fun s => asmAssertBoolRam (100 + s) failPc) ++
  ((List.range 7).flatMap fun s => asmAssertMonoRam (100 + s) (100 + s + 1) failPc)

private def hop3CrossShardBlock (failPc : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1,
    { op := opReadWitExt5 }, { op := opStoreMem, imm := Goldilocks.ofNat 130 } ] ++
  ((List.range 8).flatMap fun s =>
    [ insMoviNat 0, insMovFromR0 1,
      { op := opLoadMem, imm := Goldilocks.ofNat (100 + s) },
      { op := opReadWitExt5 }, { op := opExt5MulR0 },
      { op := opExt5AddMem, imm := Goldilocks.ofNat 130 },
      { op := opStoreMem, imm := Goldilocks.ofNat 130 } ]) ++
  [ insMoviNat 0, insMovFromR0 1, { op := opLoadMem, imm := Goldilocks.ofNat 130 } ] ++
  asmAssertExt5Zero failPc ++ [ insMoviNat 1, { op := opHaltAccept } ]

private theorem hop3FriS0_len : hop3FriS0.length = 2 := by simp [hop3FriS0]
private theorem hop3FriS1_len : hop3FriS1.length = 21 := by simp [hop3FriS1, List.length_flatMap]
private theorem hop3FriS2_len (fp : Nat) : (hop3FriS2 fp).length = 4 := by simp [hop3FriS2, asmAssertR0Eq_length]
private theorem hop3FriS3_len (fp : Nat) : (hop3FriS3 fp).length = 4 := by simp [hop3FriS3, asmAssertR0Eq_length]
private theorem hop3FriS4_len (fp : Nat) : (hop3FriS4 fp).length = 4 := by simp [hop3FriS4, asmAssertR0Eq_length]
private theorem hop3FriS5_len (fp : Nat) : (hop3FriS5 fp).length = 4 := by simp [hop3FriS5, asmAssertR0Eq_length]
private theorem hop3FriS6_len (fp : Nat) : (hop3FriS6 fp).length = 9 := by simp [hop3FriS6, asmAssertR0Eq_length]
private theorem hop3FriS7_len (fp : Nat) : (hop3FriS7 fp).length = 9 := by simp [hop3FriS7, asmAssertR0Eq_length]
private theorem hop3FriS8a_len : hop3FriS8a.length = 3 := by simp [hop3FriS8a]
private theorem hop3FriS8b_len (fp : Nat) : (hop3FriS8b fp).length = 9 := by simp [hop3FriS8b, asmAssertR0Eq_length]
private theorem hop3FriS9_len (fp : Nat) : (hop3FriS9 fp).length = 13 := by simp [hop3FriS9, asmAssertR0Eq_length]
private theorem hop3FriS10_len (fp : Nat) : (hop3FriS10 fp).length = 13 := by simp [hop3FriS10, asmAssertR0Eq_length]
private theorem hop3FriS11_len (fp : Nat) : (hop3FriS11 fp).length = 11 := by simp [hop3FriS11, asmAssertR0Eq_length]
private theorem hop3FriS12a_len : hop3FriS12a.length = 2 := by simp [hop3FriS12a]
private theorem hop3FriS12b_len (fp : Nat) : (hop3FriS12b fp).length = 13 := by simp [hop3FriS12b, asmAssertR0Eq_length]

private theorem hop3ReadFriBlock_length (fp : Nat) : (hop3ReadFriBlock fp).length = 121 := by
  simp only [hop3ReadFriBlock, List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len,
    hop3FriS3_len, hop3FriS4_len, hop3FriS5_len, hop3FriS6_len, hop3FriS7_len, hop3FriS8a_len,
    hop3FriS8b_len, hop3FriS9_len, hop3FriS10_len, hop3FriS11_len, hop3FriS12a_len, hop3FriS12b_len]

private theorem hop3ReadActiveBlock_length (fp : Nat) : (hop3ReadActiveBlock fp).length = 186 := by
  simp [hop3ReadActiveBlock, List.length_append, List.length_flatMap, asmAssertR0Eq_length,
    asmAssertBoolRam_length, asmAssertMonoRam_length]

private theorem hop3CrossShardBlock_length (fp : Nat) : (hop3CrossShardBlock fp).length = 77 := by
  simp [hop3CrossShardBlock, List.length_append, List.length_flatMap, asmAssertExt5Zero_length]

private theorem hop3_ext5_mul0 (e : GoldilocksExt5) (x : Goldilocks) :
    (e.mul ⟨Goldilocks.zero, Goldilocks.ofNat 0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩).add (GoldilocksExt5.embed x) =
      GoldilocksExt5.embed x := by
  apply toModel_injective
  have h0 : (⟨Goldilocks.zero, Goldilocks.ofNat 0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ : GoldilocksExt5) =
      GoldilocksExt5.zero := rfl
  rw [h0, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_zero, mul_zero, zero_add]

private theorem exec_hop3ReadScalars {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    (pBase ramBase n : Nat)
    (hmem : ramBase + n < hop3CoreMemSize) (hord : ramBase + n < Goldilocks.order)
    (hc : CodeAt prog pBase ((List.range n).flatMap fun i =>
      [ { op := opReadWitScalar }, { op := opExt5MulXAddR0, a1 := 0 },
        { op := opStoreMem, imm := Goldilocks.ofNat (ramBase + i) } ])) :
    ExecLeads prog pubIo hop3CoreMemSize tape pBase (pBase + 3 * n)
      (fun st => st.r1 = 0)
      (fun st st' => st'.r1 = 0 ∧
        (∀ a, (a < ramBase ∨ ramBase + n ≤ a) → st'.mem a = st.mem a)) := by
  induction n with
  | zero =>
    intro f st hpc hr1 hr
    exact ⟨f, st, by simpa using hpc, ⟨hr1, fun _ _ => rfl⟩, hr⟩
  | succ k ih =>
    have hsp : ((List.range (k + 1)).flatMap fun i =>
        ([ { op := opReadWitScalar }, { op := opExt5MulXAddR0, a1 := 0 },
           { op := opStoreMem, imm := Goldilocks.ofNat (ramBase + i) } ] : List VmInstr)) =
        ((List.range k).flatMap fun i =>
        ([ { op := opReadWitScalar }, { op := opExt5MulXAddR0, a1 := 0 },
           { op := opStoreMem, imm := Goldilocks.ofNat (ramBase + i) } ] : List VmInstr)) ++
        ([ { op := opReadWitScalar }, { op := opExt5MulXAddR0, a1 := 0 },
           { op := opStoreMem, imm := Goldilocks.ofNat (ramBase + k) } ] : List VmInstr) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hsp] at hc
    intro f st0 hpc0 hr1_0 hrun0
    obtain ⟨fa, sta, hpca, ⟨hr1a, hpres⟩, hra⟩ :=
      ih (by omega) (by omega) (codeAt_append_left hc) f st0 hpc0 hr1_0 hrun0
    have hlenK : ((List.range k).flatMap fun i =>
        ([ { op := opReadWitScalar }, { op := opExt5MulXAddR0, a1 := 0 },
           { op := opStoreMem, imm := Goldilocks.ofNat (ramBase + i) } ] : List VmInstr)).length = 3 * k := by
      simp [List.length_flatMap]; omega
    have hct := codeAt_append_right hc; rw [hlenK] at hct
    obtain ⟨hs0, h0⟩ := step_of_accept (by simpa [hpca] using hct 0 (by simp)) hra
    rcases h0 with hh | ⟨fb, stb, _, hvb, hrb⟩; · simp [vmStep, opReadWitScalar] at hh
    simp only [vmStep, not_le.mpr hs0, ↓reduceIte, opReadWitScalar, Nat.not_le.mpr (by decide : 0 < 4),
      Option.some.injEq, Sum.inr.injEq] at hvb
    subst hvb
    obtain ⟨hs1, h1⟩ := step_of_accept (by simpa [hpca, Nat.add_assoc] using hct 1 (by simp)) hrb
    rcases h1 with hh | ⟨fc, stc, _, hvc, hrc⟩; · simp [vmStep, opExt5MulXAddR0] at hh
    simp only [vmStep, not_le.mpr hs1, ↓reduceIte, opExt5MulXAddR0, vm_guard52, Bool.false_eq_true,
      hop3_ext5_mul0, Option.some.injEq, Sum.inr.injEq] at hvc
    subst hvc
    obtain ⟨hs2, h2⟩ := step_of_accept (by simpa [hpca, Nat.add_assoc] using hct 2 (by simp)) hrc
    rcases h2 with hh | ⟨fd, std, _, hvd, hrd⟩; · simp [vmStep, opStoreMem] at hh
    simp only [vmStep, not_le.mpr hs2, ↓reduceIte, opStoreMem, vm_guard52, Bool.false_eq_true,
      hr1a, gl_add0_toNat (ramBase + k) (by omega),
      not_le.mpr (by omega : ramBase + k < hop3CoreMemSize), Option.some.injEq, Sum.inr.injEq] at hvd
    subst hvd
    refine ⟨fd, _, by dsimp only; omega, ⟨rfl, fun a ha => ?_⟩, hrd⟩
    have hne : (a == ramBase + k) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact hpres a (by omega)

private theorem exec_hop3SetR1Zero {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    (pBase : Nat) (hc : CodeAt prog pBase [ insMoviNat 0, insMovFromR0 1 ]) :
    ExecLeads prog pubIo hop3CoreMemSize tape pBase (pBase + 2)
      (fun _ => True) (fun st st' => st'.r1 = 0 ∧ st'.mem = st.mem) := by
  intro f st hpc _ hr
  obtain ⟨hs0, h0⟩ := step_of_accept (by simpa [hpc] using hc 0 (by simp)) hr
  rcases h0 with hh | ⟨f1, st1, _, hv1, hr1⟩; · simp [insMoviNat, insMovi, vmStep, opAddLin] at hh
  have hst1 : st1 = { st with step := st.step + 1, pc := pBase + 1, r0 := 0 } := by
    simp only [insMoviNat, insMovi, vmStep, not_le.mpr hs0, ↓reduceIte, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), gl_movi_eq, Option.some.injEq, Sum.inr.injEq] at hv1
    rw [← hv1, hpc]; congr 1
  subst hst1
  obtain ⟨hs1, h1⟩ := step_of_accept (by simpa using hc 1 (by simp)) hr1
  rcases h1 with hh | ⟨f2, st2, _, hv2, hr2⟩; · simp [insMovFromR0, vmStep, opMovFromR0] at hh
  simp only [insMovFromR0, vmStep, not_le.mpr hs1, ↓reduceIte, opMovFromR0,
    Nat.not_le.mpr (by decide : 1 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hv2
  exact ⟨f2, st2, by rw [← hv2], ⟨by rw [← hv2], by rw [← hv2]⟩, hr2⟩

private theorem exec_hop3LoadEq {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {failPc : Nat}
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order)
    (pBase addr c : Nat)
    (haddr : addr < hop3CoreMemSize) (hord : addr < Goldilocks.order)
    (hc : CodeAt prog pBase ([ { op := opLoadMem, imm := Goldilocks.ofNat addr } ] ++ asmAssertR0Eq c failPc)) :
    ExecLeads prog pubIo hop3CoreMemSize tape pBase (pBase + 4)
      (fun st => st.r1 = 0)
      (fun st st' => (st.mem addr).c0 = Goldilocks.ofNat c ∧ st'.r1 = 0 ∧ st'.mem = st.mem) := by
  intro f st hpc hr1 hr
  obtain ⟨hs0, h0⟩ := step_of_accept (by simpa [hpc, List.cons_append] using hc 0 (by simp [asmAssertR0Eq])) hr
  rcases h0 with hh | ⟨f1, st1, _, hv1, hr1'⟩; · simp [vmStep, opLoadMem] at hh
  simp only [vmStep, not_le.mpr hs0, ↓reduceIte, opLoadMem, vm_guard52, Bool.false_eq_true,
    hr1, gl_add0_toNat addr hord,
    not_le.mpr haddr, Option.some.injEq, Sum.inr.injEq] at hv1
  subst hv1
  have hcTail := codeAt_append_right hc
  obtain ⟨f2, st2, hpc2, ⟨heq, hr1_2, hm2⟩, hr2'⟩ :=
    exec_asmAssertR0Eq hcTail hf0 hf1 hfail_lt f1 _ (by simp [hpc]) trivial hr1'
  exact ⟨f2, st2, by simpa [asmAssertR0Eq, Nat.add_assoc] using hpc2,
    ⟨heq, hr1_2, hm2⟩, hr2'⟩

private theorem exec_hop3LoadSub {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    (pBase addr c : Nat)
    (haddr : addr < hop3CoreMemSize) (hord : addr < Goldilocks.order)
    (hc : CodeAt prog pBase
      [ { op := opLoadMem, imm := Goldilocks.ofNat addr },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat c).neg } ]) :
    ExecLeads prog pubIo hop3CoreMemSize tape pBase (pBase + 2)
      (fun st => st.r1 = 0)
      (fun st st' =>
        st'.r0 = (st.mem addr).c0 - Goldilocks.ofNat c ∧
        st'.r1 = 0 ∧ st'.r2 = st.r2 ∧ st'.mem = st.mem) := by
  intro f st hpc hr1 hr
  obtain ⟨hs0, h0⟩ := step_of_accept (by simpa [hpc] using hc 0 (by simp)) hr
  rcases h0 with hh | ⟨f1, st1, _, hv1, hr1'⟩; · simp [vmStep, opLoadMem] at hh
  simp only [vmStep, not_le.mpr hs0, ↓reduceIte, opLoadMem, vm_guard52, Bool.false_eq_true,
    hr1, gl_add0_toNat addr hord,
    not_le.mpr haddr, Option.some.injEq, Sum.inr.injEq] at hv1
  subst hv1
  obtain ⟨hs1, h1⟩ := step_of_accept (by simpa [hpc] using hc 1 (by simp)) hr1'
  rcases h1 with hh | ⟨f2, st2, _, hv2, hr2'⟩; · simp [vmStep, opAddLin] at hh
  simp only [vmStep, not_le.mpr hs1, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 0 < 4),
    gl_sub_imm_eq, Option.some.injEq, Sum.inr.injEq] at hv2
  subst hv2
  let st2' : VmState := { st with step := st.step + 2, pc := st.pc + 2, r0 := (st.mem addr).c0 - Goldilocks.ofNat c, r1 := 0, e := st.mem addr }
  exact ⟨f2, st2', by dsimp only [st2']; omega, ⟨rfl, rfl, rfl, rfl⟩, hr2'⟩

private theorem exec_hop3CheckProd2 {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {failPc : Nat}
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order)
    (pBase a b c1 c2 : Nat)
    (ha : a < hop3CoreMemSize) (hb : b < hop3CoreMemSize)
    (haO : a < Goldilocks.order) (hbO : b < Goldilocks.order)
    (hc : CodeAt prog pBase
      ([ { op := opLoadMem, imm := Goldilocks.ofNat a },
         { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat c1).neg },
         insMovFromR0 2,
         { op := opLoadMem, imm := Goldilocks.ofNat b },
         { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat c2).neg },
         { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc)) :
    ExecLeads prog pubIo hop3CoreMemSize tape pBase (pBase + 9)
      (fun st => st.r1 = 0)
      (fun st st' =>
        ((st.mem a).c0 = Goldilocks.ofNat c1 ∨ (st.mem b).c0 = Goldilocks.ofNat c2) ∧
        st'.r1 = 0 ∧ st'.mem = st.mem) := by
  intro f st hpc hr1 hr
  have hc1 : CodeAt prog pBase
      [ { op := opLoadMem, imm := Goldilocks.ofNat a },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat c1).neg } ] := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by simp at hk; omega
    have := hc k (by simp [asmAssertR0Eq]; omega)
    rcases hk' with rfl | rfl <;> simpa [List.cons_append] using this
  obtain ⟨f1, st1, hp1, ⟨hr0_1, hr1_1, _, hm1⟩, hr1'⟩ := exec_hop3LoadSub pBase a c1 ha haO hc1 f st hpc hr1 hr
  obtain ⟨hs2, h2⟩ := step_of_accept (by simpa [hp1, List.cons_append] using hc 2 (by simp [asmAssertR0Eq])) hr1'
  rcases h2 with hh | ⟨f2, st2, _, hv2, hr2'⟩; · simp [insMovFromR0, vmStep, opMovFromR0] at hh
  simp only [insMovFromR0, vmStep, not_le.mpr hs2, ↓reduceIte, opMovFromR0,
    Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hv2
  subst hv2
  have hc2 : CodeAt prog (pBase + 3)
      [ { op := opLoadMem, imm := Goldilocks.ofNat b },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat c2).neg } ] := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by simp at hk; omega
    have := hc (3 + k) (by simp [asmAssertR0Eq]; omega)
    rw [Nat.add_assoc]; rcases hk' with rfl | rfl <;> simpa [List.cons_append] using this
  let st2' : VmState := { st1 with step := st1.step + 1, pc := st1.pc + 1, r2 := st1.r0 }
  obtain ⟨f3, st3, hp3, ⟨hr0_3, hr1_3, hr2_3, hm3⟩, hr3'⟩ :=
    exec_hop3LoadSub (pBase + 3) b c2 hb hbO hc2 f2 st2' (by dsimp only [st2']; omega) hr1_1 hr2'
  obtain ⟨hs5, h5⟩ := step_of_accept (by simpa [hp3, List.cons_append] using hc 5 (by simp [asmAssertR0Eq])) hr3'
  rcases h5 with hh | ⟨f4, st4, _, hv4, hr4'⟩; · simp [vmStep, opMul] at hh
  simp only [vmStep, not_le.mpr hs5, ↓reduceIte, opMul, Nat.not_le.mpr (by decide : 2 < 4),
    VmState.getReg, gl_mul_zero_add, Option.some.injEq, Sum.inr.injEq] at hv4
  subst hv4
  have hcTail : CodeAt prog (pBase + 6) (asmAssertR0Eq 0 failPc) := by
    simpa using codeAt_append_right hc
  obtain ⟨f5, st5, hp5, ⟨heq0, hr1_5, hm5⟩, hr5'⟩ :=
    exec_asmAssertR0Eq hcTail hf0 hf1 hfail_lt f4 _ (by dsimp only; omega) trivial hr4'
  have hprod0 : ((st.mem b).c0.toZMod - (Goldilocks.ofNat c2).toZMod) *
      ((st.mem a).c0.toZMod - (Goldilocks.ofNat c1).toZMod) = 0 := by
    have hz := congrArg Goldilocks.toZMod heq0
    dsimp only [st2'] at hr0_3 hr2_3 hm3
    rw [Goldilocks.toZMod_mul, hr0_3, hr2_3, hr0_1, hm1] at hz
    simpa [Goldilocks.toZMod_sub, toZMod_ofNat] using hz
  have hor : (st.mem a).c0 = Goldilocks.ofNat c1 ∨ (st.mem b).c0 = Goldilocks.ofNat c2 := by
    rcases mul_eq_zero.mp hprod0 with h2 | h1
    · exact Or.inr (toZMod_injective (sub_eq_zero.mp h2))
    · exact Or.inl (toZMod_injective (sub_eq_zero.mp h1))
  exact ⟨f5, st5, by simpa [asmAssertR0Eq] using hp5,
    ⟨hor, hr1_5.trans hr1_3, hm5.trans (hm3.trans hm1)⟩, hr5'⟩

private theorem exec_hop3CheckProd3 {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {failPc : Nat}
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order)
    (pBase a b d c1 c2 c3 : Nat)
    (ha : a < hop3CoreMemSize) (hb : b < hop3CoreMemSize) (hd : d < hop3CoreMemSize)
    (haO : a < Goldilocks.order) (hbO : b < Goldilocks.order) (hdO : d < Goldilocks.order)
    (hc : CodeAt prog pBase
      ([ { op := opLoadMem, imm := Goldilocks.ofNat a },
         { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat c1).neg },
         insMovFromR0 2,
         { op := opLoadMem, imm := Goldilocks.ofNat b },
         { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat c2).neg },
         { op := opMul, a0 := 2 },
         insMovFromR0 2,
         { op := opLoadMem, imm := Goldilocks.ofNat d },
         { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat c3).neg },
         { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc)) :
    ExecLeads prog pubIo hop3CoreMemSize tape pBase (pBase + 13)
      (fun st => st.r1 = 0)
      (fun st st' =>
        ((st.mem a).c0 = Goldilocks.ofNat c1 ∨
         (st.mem b).c0 = Goldilocks.ofNat c2 ∨
         (st.mem d).c0 = Goldilocks.ofNat c3) ∧
        st'.r1 = 0 ∧ st'.mem = st.mem) := by
  intro f st hpc hr1 hr
  have hc1 : CodeAt prog pBase
      [ { op := opLoadMem, imm := Goldilocks.ofNat a },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat c1).neg } ] := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by simp at hk; omega
    have := hc k (by simp [asmAssertR0Eq]; omega)
    rcases hk' with rfl | rfl <;> simpa [List.cons_append] using this
  obtain ⟨f1, st1, hp1, ⟨hr0_1, hr1_1, _, hm1⟩, hr1'⟩ := exec_hop3LoadSub pBase a c1 ha haO hc1 f st hpc hr1 hr
  obtain ⟨hs2, h2⟩ := step_of_accept (by simpa [hp1, List.cons_append] using hc 2 (by simp [asmAssertR0Eq])) hr1'
  rcases h2 with hh | ⟨f2, st2, _, hv2, hr2'⟩; · simp [insMovFromR0, vmStep, opMovFromR0] at hh
  simp only [insMovFromR0, vmStep, not_le.mpr hs2, ↓reduceIte, opMovFromR0,
    Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hv2
  subst hv2
  have hc2 : CodeAt prog (pBase + 3)
      [ { op := opLoadMem, imm := Goldilocks.ofNat b },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat c2).neg } ] := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by simp at hk; omega
    have := hc (3 + k) (by simp [asmAssertR0Eq]; omega)
    rw [Nat.add_assoc]; rcases hk' with rfl | rfl <;> simpa [List.cons_append] using this
  let st2' : VmState := { st1 with step := st1.step + 1, pc := st1.pc + 1, r2 := st1.r0 }
  obtain ⟨f3, st3, hp3, ⟨hr0_3, hr1_3, hr2_3, hm3⟩, hr3'⟩ :=
    exec_hop3LoadSub (pBase + 3) b c2 hb hbO hc2 f2 st2' (by dsimp only [st2']; omega) hr1_1 hr2'
  obtain ⟨hs5, h5⟩ := step_of_accept (by simpa [hp3, List.cons_append] using hc 5 (by simp [asmAssertR0Eq])) hr3'
  rcases h5 with hh | ⟨f4, st4, _, hv4, hr4'⟩; · simp [vmStep, opMul] at hh
  simp only [vmStep, not_le.mpr hs5, ↓reduceIte, opMul, Nat.not_le.mpr (by decide : 2 < 4),
    VmState.getReg, gl_mul_zero_add, Option.some.injEq, Sum.inr.injEq] at hv4
  subst hv4
  obtain ⟨hs6, h6⟩ := step_of_accept (by simpa [hp3, List.cons_append] using hc 6 (by simp [asmAssertR0Eq])) hr4'
  rcases h6 with hh | ⟨f5, st5, _, hv5, hr5'⟩; · simp [insMovFromR0, vmStep, opMovFromR0] at hh
  simp only [insMovFromR0, vmStep, not_le.mpr hs6, ↓reduceIte, opMovFromR0,
    Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hv5
  subst hv5
  have hc3 : CodeAt prog (pBase + 7)
      [ { op := opLoadMem, imm := Goldilocks.ofNat d },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat c3).neg } ] := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by simp at hk; omega
    have := hc (7 + k) (by simp [asmAssertR0Eq]; omega)
    rw [Nat.add_assoc]; rcases hk' with rfl | rfl <;> simpa [List.cons_append] using this
  let st5' : VmState := { st3 with step := st3.step + 2, pc := st3.pc + 2, r0 := st3.r0 * st3.r2, r2 := st3.r0 * st3.r2 }
  obtain ⟨f6, st6, hp6, ⟨hr0_6, hr1_6, hr2_6, hm6⟩, hr6'⟩ :=
    exec_hop3LoadSub (pBase + 7) d c3 hd hdO hc3 f5 st5' (by dsimp only [st5']; omega) hr1_3 hr5'
  obtain ⟨hs9, h9⟩ := step_of_accept (by simpa [hp6, List.cons_append] using hc 9 (by simp [asmAssertR0Eq])) hr6'
  rcases h9 with hh | ⟨f7, st7, _, hv7, hr7'⟩; · simp [vmStep, opMul] at hh
  simp only [vmStep, not_le.mpr hs9, ↓reduceIte, opMul, Nat.not_le.mpr (by decide : 2 < 4),
    VmState.getReg, gl_mul_zero_add, Option.some.injEq, Sum.inr.injEq] at hv7
  subst hv7
  have hcTail : CodeAt prog (pBase + 10) (asmAssertR0Eq 0 failPc) := by
    simpa using codeAt_append_right hc
  obtain ⟨f8, st8, hp8, ⟨heq0, hr1_8, hm8⟩, hr8'⟩ :=
    exec_asmAssertR0Eq hcTail hf0 hf1 hfail_lt f7 _ (by dsimp only; omega) trivial hr7'
  have hprod0 : ((st.mem d).c0.toZMod - (Goldilocks.ofNat c3).toZMod) *
      (((st.mem b).c0.toZMod - (Goldilocks.ofNat c2).toZMod) *
       ((st.mem a).c0.toZMod - (Goldilocks.ofNat c1).toZMod)) = 0 := by
    have hz := congrArg Goldilocks.toZMod heq0
    dsimp only [st5', st2'] at hr0_6 hr2_6 hm6 hr0_3 hr2_3 hm3
    rw [Goldilocks.toZMod_mul, hr0_6, hr2_6, Goldilocks.toZMod_mul, hr0_3, hr2_3, hr0_1, hm3, hm1] at hz
    simpa [Goldilocks.toZMod_sub, toZMod_ofNat] using hz
  have hor : (st.mem a).c0 = Goldilocks.ofNat c1 ∨
      (st.mem b).c0 = Goldilocks.ofNat c2 ∨ (st.mem d).c0 = Goldilocks.ofNat c3 := by
    rcases mul_eq_zero.mp hprod0 with h3 | h12
    · exact Or.inr (Or.inr (toZMod_injective (sub_eq_zero.mp h3)))
    · rcases mul_eq_zero.mp h12 with h2 | h1
      · exact Or.inr (Or.inl (toZMod_injective (sub_eq_zero.mp h2)))
      · exact Or.inl (toZMod_injective (sub_eq_zero.mp h1))
  exact ⟨f8, st8, by simpa [asmAssertR0Eq] using hp8,
    ⟨hor, hr1_8.trans hr1_6, hm8.trans (hm6.trans (hm3.trans hm1))⟩, hr8'⟩

private theorem exec_hop3ReadFriBlock {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {pcAfterVk failPc : Nat}
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order)
    (hFriC' : CodeAt prog pcAfterVk (hop3ReadFriBlock failPc))
    (f2 : Nat) (st2 : VmState) (hpc2 : st2.pc = pcAfterVk)
    (hr2 : runMicroVmFuel prog pubIo hop3CoreMemSize tape f2 st2 = some true) :
    ∃ (fri : FriParams) (f3 : Nat) (st3 : VmState),
      meetsCdhz25FloorHop3 0 fri = true ∧
      st3.pc = pcAfterVk + (hop3ReadFriBlock failPc).length ∧
      runMicroVmFuel prog pubIo hop3CoreMemSize tape f3 st3 = some true := by
  have hmemSz : 500 < hop3CoreMemSize := by unfold hop3CoreMemSize; decide
  let fS0 := hop3FriS0
  let fS1 := hop3FriS1
  let fS2 := hop3FriS2 failPc
  let fS3 := hop3FriS3 failPc
  let fS4 := hop3FriS4 failPc
  let fS5 := hop3FriS5 failPc
  let fS6 := hop3FriS6 failPc
  let fS7 := hop3FriS7 failPc
  let fS8a := hop3FriS8a
  let fS8b := hop3FriS8b failPc
  let fS9 := hop3FriS9 failPc
  let fS10 := hop3FriS10 failPc
  let fS11 := hop3FriS11 failPc
  let fS12a := hop3FriS12a
  let fS12b := hop3FriS12b failPc
  have hFriEq : hop3ReadFriBlock failPc =
      fS0 ++ fS1 ++ fS2 ++ fS3 ++ fS4 ++ fS5 ++ fS6 ++ fS7 ++ fS8a ++ fS8b ++
      fS9 ++ fS10 ++ fS11 ++ fS12a ++ fS12b := rfl
  rw [hFriEq] at hFriC'
  have c12b := codeAt_append_right hFriC'
  have p12a := codeAt_append_left hFriC'
  have c12a := codeAt_append_right p12a; have p11 := codeAt_append_left p12a
  have c11  := codeAt_append_right p11;  have p10 := codeAt_append_left p11
  have c10  := codeAt_append_right p10;  have p9  := codeAt_append_left p10
  have c9   := codeAt_append_right p9;   have p8b := codeAt_append_left p9
  have c8b  := codeAt_append_right p8b;  have p8a := codeAt_append_left p8b
  have c8a  := codeAt_append_right p8a;  have p7  := codeAt_append_left p8a
  have c7   := codeAt_append_right p7;   have p6  := codeAt_append_left p7
  have c6   := codeAt_append_right p6;   have p5  := codeAt_append_left p6
  have c5   := codeAt_append_right p5;   have p4  := codeAt_append_left p5
  have c4   := codeAt_append_right p4;   have p3  := codeAt_append_left p4
  have c3   := codeAt_append_right p3;   have p2  := codeAt_append_left p3
  have c2   := codeAt_append_right p2;   have p1  := codeAt_append_left p2
  have c1   := codeAt_append_right p1;   have c0  := codeAt_append_left p1
  have hOrd50 : 50 < Goldilocks.order := by unfold Goldilocks.order; omega
  obtain ⟨fa0, sta0, hpa0, ⟨hr1_a0, _⟩, hra0⟩ := exec_hop3SetR1Zero _ c0 f2 st2 hpc2 trivial hr2
  obtain ⟨fa1, sta1, hpa1, ⟨hr1_a1, _⟩, hra1⟩ :=
    exec_hop3ReadScalars _ 40 7 (by omega) (by omega) c1 fa0 sta0 hpa0 hr1_a0 hra0
  obtain ⟨fa2, sta2, hpa2, ⟨_, hr1_a2, hm2⟩, hra2⟩ :=
    exec_hop3LoadEq hf0 hf1 hfail_lt _ 40 0 (by omega) (by omega) c2 fa1 sta1
      (by rw [hpa1]; simp only [fS0, fS1, List.length_append, hop3FriS0_len, hop3FriS1_len]) hr1_a1 hra1
  obtain ⟨fa3, sta3, hpa3, ⟨_, hr1_a3, hm3⟩, hra3⟩ :=
    exec_hop3LoadEq hf0 hf1 hfail_lt _ 41 0 (by omega) (by omega) c3 fa2 sta2
      (by rw [hpa2]; simp only [fS0, fS1, fS2, List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len]) hr1_a2 hra2
  obtain ⟨fa4, sta4, hpa4, ⟨_, hr1_a4, hm4⟩, hra4⟩ :=
    exec_hop3LoadEq hf0 hf1 hfail_lt _ 42 28 (by omega) (by omega) c4 fa3 sta3
      (by rw [hpa3]; simp only [fS0, fS1, fS2, fS3, List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len, hop3FriS3_len]) hr1_a3 hra3
  obtain ⟨fa5, sta5, hpa5, ⟨_, hr1_a5, hm5⟩, hra5⟩ :=
    exec_hop3LoadEq hf0 hf1 hfail_lt _ 45 8 (by omega) (by omega) c5 fa4 sta4
      (by rw [hpa4]; simp only [fS0, fS1, fS2, fS3, fS4, List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len, hop3FriS3_len, hop3FriS4_len]) hr1_a4 hra4
  obtain ⟨fa6, sta6, hpa6, ⟨hmla, hr1_a6, hm6⟩, hra6⟩ :=
    exec_hop3CheckProd2 hf0 hf1 hfail_lt _ 44 44 3 4 (by omega) (by omega) (by omega) (by omega) c6 fa5 sta5
      (by rw [hpa5]; simp only [fS0, fS1, fS2, fS3, fS4, fS5, List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len, hop3FriS3_len, hop3FriS4_len, hop3FriS5_len]) hr1_a5 hra5
  obtain ⟨fa7, sta7, hpa7, ⟨hlb, hr1_a7, hm7⟩, hra7⟩ :=
    exec_hop3CheckProd2 hf0 hf1 hfail_lt _ 43 43 3 4 (by omega) (by omega) (by omega) (by omega) c7 fa6 sta6
      (by rw [hpa6]; simp only [fS0, fS1, fS2, fS3, fS4, fS5, fS6, List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len, hop3FriS3_len, hop3FriS4_len, hop3FriS5_len, hop3FriS6_len]) hr1_a6 hra6
  have hc8a' : CodeAt prog (pcAfterVk + (fS0 ++ fS1 ++ fS2 ++ fS3 ++ fS4 ++ fS5 ++ fS6 ++ fS7).length)
      ((List.range 1).flatMap fun i =>
        [ { op := opReadWitScalar }, { op := opExt5MulXAddR0, a1 := 0 },
          { op := opStoreMem, imm := Goldilocks.ofNat (47 + i) } ]) := by
    simpa [fS8a, hop3FriS8a] using c8a
  obtain ⟨fa8a, sta8a, hpa8a, ⟨hr1_a8a, hpres8a⟩, hra8a⟩ :=
    exec_hop3ReadScalars _ 47 1 (by omega) (by omega) hc8a' fa7 sta7
      (by rw [hpa7]; simp only [fS0, fS1, fS2, fS3, fS4, fS5, fS6, fS7, List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len, hop3FriS3_len, hop3FriS4_len, hop3FriS5_len, hop3FriS6_len, hop3FriS7_len]) hr1_a7 hra7
  obtain ⟨fa8b, sta8b, hpa8b, ⟨hchk1, hr1_a8b, hm8b⟩, hra8b⟩ :=
    exec_hop3CheckProd2 hf0 hf1 hfail_lt _ 43 47 4 187 (by omega) (by omega) (by omega) (by omega) c8b fa8a sta8a
      (by rw [hpa8a]; simp only [fS0, fS1, fS2, fS3, fS4, fS5, fS6, fS7, fS8a, List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len, hop3FriS3_len, hop3FriS4_len, hop3FriS5_len, hop3FriS6_len, hop3FriS7_len, hop3FriS8a_len]) hr1_a8a hra8a
  obtain ⟨fa9, sta9, hpa9, ⟨hchk2, hr1_a9, hm9⟩, hra9⟩ :=
    exec_hop3CheckProd3 hf0 hf1 hfail_lt _ 43 47 47 3 142 136 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c9 fa8b sta8b
      (by rw [hpa8b]; simp only [fS0, fS1, fS2, fS3, fS4, fS5, fS6, fS7, fS8a, fS8b, List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len, hop3FriS3_len, hop3FriS4_len, hop3FriS5_len, hop3FriS6_len, hop3FriS7_len, hop3FriS8a_len, hop3FriS8b_len]) hr1_a8b hra8b
  obtain ⟨fa10, sta10, hpa10, ⟨hchk3, hr1_a10, hm10⟩, hra10⟩ :=
    exec_hop3CheckProd3 hf0 hf1 hfail_lt _ 43 44 47 3 3 142 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c10 fa9 sta9
      (by rw [hpa9]; simp only [fS0, fS1, fS2, fS3, fS4, fS5, fS6, fS7, fS8a, fS8b, fS9, List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len, hop3FriS3_len, hop3FriS4_len, hop3FriS5_len, hop3FriS6_len, hop3FriS7_len, hop3FriS8a_len, hop3FriS8b_len, hop3FriS9_len]) hr1_a9 hra9
  have hp10_eq : sta10.pc = pcAfterVk + (fS0 ++ fS1 ++ fS2 ++ fS3 ++ fS4 ++ fS5 ++ fS6 ++ fS7 ++ fS8a ++ fS8b ++ fS9 ++ fS10).length := by
    rw [hpa10]; simp only [fS0, fS1, fS2, fS3, fS4, fS5, fS6, fS7, fS8a, fS8b, fS9, fS10, List.length_append,
      hop3FriS0_len, hop3FriS1_len, hop3FriS2_len, hop3FriS3_len, hop3FriS4_len, hop3FriS5_len,
      hop3FriS6_len, hop3FriS7_len, hop3FriS8a_len, hop3FriS8b_len, hop3FriS9_len, hop3FriS10_len]
  obtain ⟨hs11_0, h11_0⟩ := step_of_accept (by simpa [hp10_eq, fS11, hop3FriS11, List.cons_append] using c11 0 (by simp [fS11, hop3FriS11_len])) hra10
  rcases h11_0 with hh | ⟨fb1, stb1, _, hvb1, hrb1⟩; · simp [vmStep, opLoadMem] at hh
  simp only [vmStep, not_le.mpr hs11_0, ↓reduceIte, opLoadMem, vm_guard52, Bool.false_eq_true,
    hr1_a10, gl_add0_toNat 47 (by omega),
    not_le.mpr (by omega : 47 < hop3CoreMemSize), Option.some.injEq, Sum.inr.injEq] at hvb1
  subst hvb1
  obtain ⟨hs11_1, h11_1⟩ := step_of_accept (by simpa [hp10_eq, fS11, hop3FriS11, List.cons_append] using c11 1 (by simp [fS11, hop3FriS11_len])) hrb1
  rcases h11_1 with hh | ⟨fb2, stb2, _, hvb2, hrb2⟩; · simp [insMovFromR0, vmStep, opMovFromR0] at hh
  simp only [insMovFromR0, vmStep, not_le.mpr hs11_1, ↓reduceIte, opMovFromR0,
    Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hvb2
  subst hvb2
  obtain ⟨hs11_2, h11_2⟩ := step_of_accept (by simpa [hp10_eq, fS11, hop3FriS11, List.cons_append] using c11 2 (by simp [fS11, hop3FriS11_len])) hrb2
  rcases h11_2 with hh | ⟨fb3, stb3, _, hvb3, hrb3⟩; · simp [vmStep, opLoadMem] at hh
  simp only [vmStep, not_le.mpr hs11_2, ↓reduceIte, opLoadMem, vm_guard52, Bool.false_eq_true,
    gl_add0_toNat 46 (by omega),
    not_le.mpr (by omega : 46 < hop3CoreMemSize), Option.some.injEq, Sum.inr.injEq] at hvb3
  subst hvb3
  obtain ⟨hs11_3, h11_3⟩ := step_of_accept (by simpa [hp10_eq, fS11, hop3FriS11, List.cons_append] using c11 3 (by simp [fS11, hop3FriS11_len])) hrb3
  rcases h11_3 with hh | ⟨fb4, stb4, _, hvb4, hrb4⟩; · simp [vmStep, opSub] at hh
  simp only [vmStep, not_le.mpr hs11_3, ↓reduceIte, opSub, Nat.not_le.mpr (by decide : 2 < 4),
    VmState.getReg, gl_sub_zero_add, Option.some.injEq, Sum.inr.injEq] at hvb4
  subst hvb4
  obtain ⟨hs11_4, h11_4⟩ := step_of_accept (by simpa [hp10_eq, fS11, hop3FriS11, List.cons_append] using c11 4 (by simp [fS11, hop3FriS11_len])) hrb4
  rcases h11_4 with hh | ⟨fb5, stb5, _, hvb5, hrb5⟩; · simp [vmStep, opSplitU64, splitModeByte] at hh
  simp only [vmStep, not_le.mpr hs11_4, ↓reduceIte, opSplitU64, splitModeByte,
    Option.some.injEq, Sum.inr.injEq] at hvb5
  subst hvb5
  obtain ⟨hs11_5, h11_5⟩ := step_of_accept (by simpa [hp10_eq, fS11, hop3FriS11, List.cons_append] using c11 5 (by simp [fS11, hop3FriS11_len])) hrb5
  rcases h11_5 with hh | ⟨fb6, stb6, _, hvb6, hrb6⟩; · simp [insMovToR0, vmStep, opAddLin] at hh
  simp only [insMovToR0, vmStep, not_le.mpr hs11_5, ↓reduceIte, opAddLin,
    Nat.not_le.mpr (by decide : 1 < 4), VmState.getReg, gl_movToR0_eq, Option.some.injEq, Sum.inr.injEq] at hvb6
  subst hvb6
  obtain ⟨hs11_6, h11_6⟩ := step_of_accept (by simpa [hp10_eq, fS11, hop3FriS11, List.cons_append] using c11 6 (by simp [fS11, hop3FriS11_len])) hrb6
  rcases h11_6 with hh | ⟨fb7, stb7, _, hvb7, hrb7⟩; · simp [vmStep, opSplitU64, splitModeByte] at hh
  simp only [vmStep, not_le.mpr hs11_6, ↓reduceIte, opSplitU64, splitModeByte,
    Option.some.injEq, Sum.inr.injEq] at hvb7
  subst hvb7
  obtain ⟨hs11_7, h11_7⟩ := step_of_accept (by simpa [hp10_eq, fS11, hop3FriS11, List.cons_append] using c11 7 (by simp [fS11, hop3FriS11_len])) hrb7
  rcases h11_7 with hh | ⟨fb8, stb8, _, hvb8, hrb8⟩; · simp [insMovToR0, vmStep, opAddLin] at hh
  simp only [insMovToR0, vmStep, not_le.mpr hs11_7, ↓reduceIte, opAddLin,
    Nat.not_le.mpr (by decide : 1 < 4), VmState.getReg, gl_movToR0_eq, Option.some.injEq, Sum.inr.injEq] at hvb8
  subst hvb8
  have hq2_eq : Goldilocks.ofNat ((Goldilocks.ofNat (((sta10.mem 46).c0 - (sta10.mem 47).c0).toNat / 256)).toNat / 256) =
      Goldilocks.ofNat (((sta10.mem 46).c0 - (sta10.mem 47).c0).toNat / 256 / 256) := by
    have hlt1 : ((sta10.mem 46).c0 - (sta10.mem 47).c0).toNat / 256 < Goldilocks.order := by
      have := Goldilocks.toNat_lt_order ((sta10.mem 46).c0 - (sta10.mem 47).c0); omega
    rw [gl_toNat_ofNat_of_lt hlt1]
  have hc11Tail : CodeAt prog (sta10.pc + 8) (asmAssertR0Eq 0 failPc) := by
    have h := codeAt_append_right (show CodeAt prog _ (_ ++ asmAssertR0Eq 0 failPc) from c11)
    simpa [hp10_eq] using h
  obtain ⟨fa11, sta11, hpa11, ⟨hq2_0, _, hm11⟩, hra11⟩ :=
    exec_asmAssertR0Eq hc11Tail hf0 hf1 hfail_lt fb8 _ rfl trivial hrb8
  rw [hq2_eq] at hq2_0
  have hdiff_lt65536 : ((sta10.mem 46).c0 - (sta10.mem 47).c0).toNat < 65536 := by
    have hlt2 : ((sta10.mem 46).c0 - (sta10.mem 47).c0).toNat / 256 / 256 < Goldilocks.order := by
      have := Goldilocks.toNat_lt_order ((sta10.mem 46).c0 - (sta10.mem 47).c0); omega
    have hq2z : ((sta10.mem 46).c0 - (sta10.mem 47).c0).toNat / 256 / 256 = 0 :=
      gl_ofNat_inj_of_lt hlt2 (by unfold Goldilocks.order; omega) hq2_0
    omega
  obtain ⟨fa12a, sta12a, hpa12a, ⟨hr1_a12a, hm12a⟩, hra12a⟩ :=
    exec_hop3SetR1Zero _ c12a fa11 sta11
      (by rw [hpa11, hp10_eq]; simp only [fS0, fS1, fS2, fS3, fS4, fS5, fS6, fS7, fS8a, fS8b, fS9, fS10, fS11,
            List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len, hop3FriS3_len, hop3FriS4_len,
            hop3FriS5_len, hop3FriS6_len, hop3FriS7_len, hop3FriS8a_len, hop3FriS8b_len, hop3FriS9_len,
            hop3FriS10_len, hop3FriS11_len, asmAssertR0Eq_length]) trivial hra11
  obtain ⟨fa12b, sta12b, hpa12b, ⟨hchk136, _, _⟩, hra12b⟩ :=
    exec_hop3CheckProd3 hf0 hf1 hfail_lt _ 47 47 46 187 142 136 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c12b fa12a sta12a
      (by rw [hpa12a]; simp only [fS0, fS1, fS2, fS3, fS4, fS5, fS6, fS7, fS8a, fS8b, fS9, fS10, fS11, fS12a,
            List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len, hop3FriS3_len, hop3FriS4_len,
            hop3FriS5_len, hop3FriS6_len, hop3FriS7_len, hop3FriS8a_len, hop3FriS8b_len, hop3FriS9_len,
            hop3FriS10_len, hop3FriS11_len, hop3FriS12a_len]) hr1_a12a hra12a
  have hmem12 : sta12a.mem = sta10.mem := hm12a.trans hm11
  rw [hmem12] at hchk136
  rw [hm10, hm9, hm8b] at hdiff_lt65536 hchk136
  rw [hm9, hm8b] at hchk3
  rw [hm8b] at hchk2
  rw [hpres8a 43 (by omega), hm7, hm6, hm5, hm4, hm3, hm2] at hchk1 hchk2 hchk3
  rw [hpres8a 44 (by omega), hm7, hm6, hm5, hm4, hm3, hm2] at hchk3
  rw [hpres8a 46 (by omega), hm7, hm6, hm5, hm4, hm3, hm2] at hdiff_lt65536 hchk136
  rw [hm6, hm5, hm4, hm3, hm2] at hlb
  rw [hm5, hm4, hm3, hm2] at hmla
  let lb := (sta1.mem 43).c0
  let mla := (sta1.mem 44).c0
  let nq := (sta1.mem 46).c0
  let minQ := (sta8a.mem 47).c0
  have hge_minQ : ∀ m : Nat, m ≤ 200 → minQ = Goldilocks.ofNat m → m ≤ nq.toNat := by
    intro m hm hminEq
    by_contra hlt
    have hnq_lt : nq.toNat < m := by omega
    have hsub_nat : (nq - minQ).toNat = Goldilocks.order + nq.toNat - m := by
      have hord_big : 100000 < Goldilocks.order := by unfold Goldilocks.order; omega
      have h1 : Goldilocks.ofNat (Goldilocks.order + nq.toNat - m) = nq - minQ := by
        apply toZMod_injective
        rw [toZMod_ofNat, Goldilocks.toZMod_sub, hminEq, toZMod_ofNat]
        have hnq_z : nq.toZMod = (nq.toNat : GoldilocksField) := by
          rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
        rw [hnq_z, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
      rw [← h1, gl_toNat_ofNat_of_lt (by omega)]
    have hord_big : 100000 < Goldilocks.order := by unfold Goldilocks.order; omega
    have : (nq - minQ).toNat < 65536 := hdiff_lt65536
    omega
  have hgl_ne : ∀ x y : Nat, x < 200 → y < 200 → x ≠ y →
      Goldilocks.ofNat x ≠ Goldilocks.ofNat y := by
    intro x y hx hy hne hEq
    have hord : 200 < Goldilocks.order := by unfold Goldilocks.order; omega
    exact hne (gl_ofNat_inj_of_lt (by omega) (by omega) hEq)
  let fri : FriParams := {
    logBlowup := lb.toNat
    maxLogArity := mla.toNat
    logFinalPolyLen := 8
    numQueries := nq.toNat
    commitPowBits := 0
    queryPowBits := 28
  }
  have hfri_ok : meetsCdhz25FloorHop3 0 fri = true := by
    unfold meetsCdhz25FloorHop3
    simp only [fri, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq]
    rcases hlb with hlb3 | hlb4
    · have hmin187 : minQ = Goldilocks.ofNat 187 := by
        rcases hchk1 with h34 | h187
        · exact absurd (hlb3.symm.trans h34) (hgl_ne 3 4 (by decide) (by decide) (by decide))
        · exact h187
      have hq187 : 187 ≤ nq.toNat := hge_minQ 187 (by decide) hmin187
      have hlb_n : lb.toNat = 3 := by dsimp only [lb]; rw [hlb3, gl_toNat_ofNat_of_lt (by unfold Goldilocks.order; omega)]
      have hmla_n : mla.toNat = 3 ∨ mla.toNat = 4 := by
        rcases hmla with h3 | h4
        · exact Or.inl (by dsimp only [mla]; rw [h3, gl_toNat_ofNat_of_lt (by unfold Goldilocks.order; omega)])
        · exact Or.inr (by dsimp only [mla]; rw [h4, gl_toNat_ofNat_of_lt (by unfold Goldilocks.order; omega)])
      exact Or.inl (Or.inl ⟨⟨⟨hlb_n, hmla_n⟩, trivial⟩, hq187⟩)
    · have hlb_n : lb.toNat = 4 := by dsimp only [lb]; rw [hlb4, gl_toNat_ofNat_of_lt (by unfold Goldilocks.order; omega)]
      have hmla_n : mla.toNat = 3 ∨ mla.toNat = 4 := by
        rcases hmla with h3 | h4
        · exact Or.inl (by dsimp only [mla]; rw [h3, gl_toNat_ofNat_of_lt (by unfold Goldilocks.order; omega)])
        · exact Or.inr (by dsimp only [mla]; rw [h4, gl_toNat_ofNat_of_lt (by unfold Goldilocks.order; omega)])
      have hmin142_or_136 : minQ = Goldilocks.ofNat 142 ∨ minQ = Goldilocks.ofNat 136 := by
        rcases hchk2 with h43 | h142 | h136
        · exact absurd (hlb4.symm.trans h43) (hgl_ne 4 3 (by decide) (by decide) (by decide))
        · exact Or.inl h142
        · exact Or.inr h136
      rcases hmin142_or_136 with h142 | h136
      · have hq142 : 142 ≤ nq.toNat := hge_minQ 142 (by decide) h142
        exact Or.inl (Or.inr ⟨⟨⟨hlb_n, hmla_n⟩, trivial⟩, hq142⟩)
      · have hmla3 : mla = Goldilocks.ofNat 3 := by
          rcases hchk3 with h43 | hm3 | hm142
          · exact absurd (hlb4.symm.trans h43) (hgl_ne 4 3 (by decide) (by decide) (by decide))
          · exact hm3
          · exact absurd (h136.symm.trans hm142) (hgl_ne 136 142 (by decide) (by decide) (by decide))
        have hnq136 : nq = Goldilocks.ofNat 136 := by
          rcases hchk136 with hm187 | hm142 | hnq
          · exact absurd (h136.symm.trans hm187) (hgl_ne 136 187 (by decide) (by decide) (by decide))
          · exact absurd (h136.symm.trans hm142) (hgl_ne 136 142 (by decide) (by decide) (by decide))
          · exact hnq
        have hmla_3 : mla.toNat = 3 := by rw [hmla3, gl_toNat_ofNat_of_lt (by unfold Goldilocks.order; omega)]
        have hnq_136 : nq.toNat = 136 := by rw [hnq136, gl_toNat_ofNat_of_lt (by unfold Goldilocks.order; omega)]
        exact Or.inr ⟨⟨⟨hlb_n, hmla_3⟩, trivial⟩, hnq_136⟩
  refine ⟨fri, fa12b, sta12b, hfri_ok, ?_, hra12b⟩
  rw [hpa12b, hFriEq]
  simp only [fS0, fS1, fS2, fS3, fS4, fS5, fS6, fS7, fS8a, fS8b, fS9, fS10, fS11, fS12a, fS12b,
    List.length_append, hop3FriS0_len, hop3FriS1_len, hop3FriS2_len, hop3FriS3_len, hop3FriS4_len,
    hop3FriS5_len, hop3FriS6_len, hop3FriS7_len, hop3FriS8a_len, hop3FriS8b_len, hop3FriS9_len,
    hop3FriS10_len, hop3FriS11_len, hop3FriS12a_len, hop3FriS12b_len]

private theorem exec_hop3ReadActiveBlock {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {pcAct failPc : Nat}
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order)
    (hActC' : CodeAt prog pcAct (hop3ReadActiveBlock failPc))
    (f3 : Nat) (st3 : VmState) (hpc3 : st3.pc = pcAct)
    (hr3 : runMicroVmFuel prog pubIo hop3CoreMemSize tape f3 st3 = some true) :
    ∃ (S : Nat) (active : Fin 8 → Goldilocks) (f4 : Nat) (st4 : VmState),
      1 ≤ S ∧ S ≤ hop3MaxShards ∧
      (∀ s : Fin 8, s.val < S → active s = 1) ∧
      (∀ s : Fin 8, S ≤ s.val → active s = 0) ∧
      (∀ s : Fin 8, (st4.mem (100 + s.val)).c0 = active s) ∧
      st4.pc = pcAct + (hop3ReadActiveBlock failPc).length ∧
      runMicroVmFuel prog pubIo hop3CoreMemSize tape f4 st4 = some true := by
  have hmemSz : 500 < hop3CoreMemSize := by unfold hop3CoreMemSize; decide
  have hboolLoop : ∀ (pBase ramBase n : Nat),
      ramBase + n < hop3CoreMemSize → ramBase + n < Goldilocks.order →
      CodeAt prog pBase ((List.range n).flatMap fun s => asmAssertBoolRam (ramBase + s) failPc) →
      ExecLeads prog pubIo hop3CoreMemSize tape pBase (pBase + 9 * n)
        (fun _ => True)
        (fun st st' =>
          (∀ s < n, (st.mem (ramBase + s)).c0 * ((st.mem (ramBase + s)).c0 - 1) = Goldilocks.zero) ∧
          st'.mem = st.mem) := by
    intro pBase ramBase n
    induction n with
    | zero =>
      intro _ _ _ f st hpc _ hr
      exact ⟨f, st, by simpa using hpc, ⟨fun s hs => by omega, rfl⟩, hr⟩
    | succ k ih =>
      intro hmem hord hc
      have hsp : ((List.range (k + 1)).flatMap fun s => asmAssertBoolRam (ramBase + s) failPc) =
          ((List.range k).flatMap fun s => asmAssertBoolRam (ramBase + s) failPc) ++
          asmAssertBoolRam (ramBase + k) failPc := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hsp] at hc
      intro f st0 hpc0 _ hrun0
      obtain ⟨fa, sta, hpca, ⟨hprev, hma⟩, hra⟩ :=
        ih (by omega) (by omega) (codeAt_append_left hc) f st0 hpc0 trivial hrun0
      have hlenK : ((List.range k).flatMap fun s => asmAssertBoolRam (ramBase + s) failPc).length = 9 * k := by
        simp [List.length_flatMap, asmAssertBoolRam]; omega
      have hct := codeAt_append_right hc; rw [hlenK] at hct
      obtain ⟨fb, stb, hpcb, ⟨hlast, _, hmb⟩, hrb⟩ :=
        exec_asmAssertBoolRam hct hf0 hf1 (by omega) (by omega) hfail_lt fa sta hpca trivial hra
      refine ⟨fb, stb, by simp [asmAssertBoolRam] at hpcb; omega, ⟨fun s hs => ?_, hmb.trans hma⟩, hrb⟩
      by_cases hsk : s < k
      · exact hprev s hsk
      · have hseq : s = k := by omega
        subst hseq; rwa [hma] at hlast
  have hmonoLoop : ∀ (pBase ramBase n : Nat),
      ramBase + n + 1 < hop3CoreMemSize → ramBase + n + 1 < Goldilocks.order →
      CodeAt prog pBase ((List.range n).flatMap fun s =>
        asmAssertMonoRam (ramBase + s) (ramBase + s + 1) failPc) →
      ExecLeads prog pubIo hop3CoreMemSize tape pBase (pBase + 12 * n)
        (fun _ => True)
        (fun st st' =>
          (∀ s < n, (st.mem (ramBase + s + 1)).c0 * ((1 : Goldilocks) - (st.mem (ramBase + s)).c0) =
            Goldilocks.zero) ∧ st'.mem = st.mem) := by
    intro pBase ramBase n
    induction n with
    | zero =>
      intro _ _ _ f st hpc _ hr
      exact ⟨f, st, by simpa using hpc, ⟨fun s hs => by omega, rfl⟩, hr⟩
    | succ k ih =>
      intro hmem hord hc
      have hsp : ((List.range (k + 1)).flatMap fun s =>
          asmAssertMonoRam (ramBase + s) (ramBase + s + 1) failPc) =
          ((List.range k).flatMap fun s =>
          asmAssertMonoRam (ramBase + s) (ramBase + s + 1) failPc) ++
          asmAssertMonoRam (ramBase + k) (ramBase + k + 1) failPc := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hsp] at hc
      intro f st0 hpc0 _ hrun0
      obtain ⟨fa, sta, hpca, ⟨hprev, hma⟩, hra⟩ :=
        ih (by omega) (by omega) (codeAt_append_left hc) f st0 hpc0 trivial hrun0
      have hlenK : ((List.range k).flatMap fun s =>
          asmAssertMonoRam (ramBase + s) (ramBase + s + 1) failPc).length = 12 * k := by
        simp [List.length_flatMap, asmAssertMonoRam]; omega
      have hct := codeAt_append_right hc; rw [hlenK] at hct
      obtain ⟨fb, stb, hpcb, ⟨hlast, _, hmb⟩, hrb⟩ :=
        exec_asmAssertMonoRam hct hf0 hf1 (by omega) (by omega) (by omega) (by omega) hfail_lt fa sta hpca trivial hra
      refine ⟨fb, stb, by simp [asmAssertMonoRam] at hpcb; omega, ⟨fun s hs => ?_, hmb.trans hma⟩, hrb⟩
      by_cases hsk : s < k
      · exact hprev s hsk
      · have hseq : s = k := by omega
        subst hseq; rwa [hma] at hlast
  unfold hop3ReadActiveBlock at hActC'
  have cMono := codeAt_append_right hActC'
  have pBool := codeAt_append_left hActC'
  have cBool := codeAt_append_right pBool
  have pAct0 := codeAt_append_left pBool
  have pRd   := codeAt_append_left (codeAt_append_left pAct0)
  have cRd   := codeAt_append_right pRd
  have cInit := codeAt_append_left pRd
  have hOrd120 : 120 < Goldilocks.order := by unfold Goldilocks.order; omega
  obtain ⟨fa0, sta0, hpa0, ⟨hr1_a0, _⟩, hra0⟩ := exec_hop3SetR1Zero _ cInit f3 st3 hpc3 trivial hr3
  obtain ⟨fa1, sta1, hpa1, ⟨hr1_a1, _⟩, hra1⟩ :=
    exec_hop3ReadScalars _ 100 8 (by omega) (by omega) cRd fa0 sta0 hpa0 hr1_a0 hra0
  let aRd : List VmInstr := [ insMoviNat 0, insMovFromR0 1 ] ++ ((List.range 8).flatMap fun s =>
    [ { op := opReadWitScalar }, { op := opExt5MulXAddR0, a1 := 0 },
      { op := opStoreMem, imm := Goldilocks.ofNat (100 + s) } ])
  let aAct0 : List VmInstr := [ { op := opLoadMem, imm := Goldilocks.ofNat 100 } ] ++ asmAssertR0Eq 1 failPc
  have hlenRd : aRd.length = 2 + 3 * 8 := by
    simp [aRd, List.length_flatMap]
  have hAct0C : CodeAt prog (pcAct + 2 + 3 * 8) aAct0 := by
    have h := codeAt_append_right (show CodeAt prog pcAct (aRd ++ aAct0) from by
      simpa [aRd, aAct0, List.append_assoc] using pAct0)
    simpa [hlenRd, Nat.add_assoc] using h
  obtain ⟨fa2, sta2, hpa2, ⟨ha0_1, _, hm2⟩, hra2⟩ :=
    exec_hop3LoadEq hf0 hf1 hfail_lt _ 100 1 (by omega) (by omega) hAct0C fa1 sta1 hpa1 hr1_a1 hra1
  have hlenAct0 : (aRd ++ aAct0).length = 2 + 3 * 8 + 4 := by
    simp [aRd, aAct0, List.length_flatMap, asmAssertR0Eq_length]
  obtain ⟨fa3, sta3, hpa3, ⟨hbools, hm3⟩, hra3⟩ :=
    hboolLoop _ 100 8 (by omega) (by omega) cBool fa2 sta2
      (by rw [hpa2]; simpa [aRd, aAct0, List.append_assoc, Nat.add_assoc] using congrArg (pcAct + ·) hlenAct0.symm)
      trivial hra2
  have hlenBool : ((aRd ++ aAct0) ++
      ((List.range 8).flatMap fun s => asmAssertBoolRam (100 + s) failPc)).length =
      2 + 3 * 8 + 4 + 9 * 8 := by
    simp [aRd, aAct0, List.length_flatMap, asmAssertR0Eq_length, asmAssertBoolRam_length]
  obtain ⟨fa4, sta4, hpa4, ⟨hmonos, hm4⟩, hra4⟩ :=
    hmonoLoop _ 100 7 (by omega) (by omega) cMono fa3 sta3
      (by rw [hpa3]; rw [show _ + 9 * 8 = pcAct + (2 + 3 * 8 + 4 + 9 * 8) by
            simpa [aRd, aAct0, List.append_assoc, Nat.add_assoc] using congrArg (fun x => pcAct + x + 9 * 8) hlenAct0]
          simpa [aRd, aAct0, List.append_assoc] using congrArg (pcAct + ·) hlenBool.symm)
      trivial hra3
  let active : Fin 8 → Goldilocks := fun s => (sta1.mem (100 + s.val)).c0
  have hresAct : ∀ r ∈ shardActivationResiduals active, r = Goldilocks.zero := by
    intro r hr
    unfold shardActivationResiduals at hr
    rcases List.mem_cons.mp hr with rfl | htail
    · apply toZMod_injective
      rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, gl_toZMod_zero]
      show (sta1.mem 100).c0.toZMod - 1 = 0
      rw [ha0_1, toZMod_ofNat]; norm_num
    · rcases List.mem_append.mp htail with hb | hm
      · rcases List.mem_map.mp hb with ⟨s, _, rfl⟩
        have h := hbools s.val s.isLt
        rwa [hm2] at h
      · rcases List.mem_map.mp hm with ⟨s, _, rfl⟩
        have h := hmonos s.val s.isLt
        rwa [hm3, hm2] at h
  obtain ⟨S, ⟨hS1, hS8, hlt, hge⟩, _⟩ := shardActivationResiduals_sound active hresAct
  refine ⟨S, active, fa4, sta4, hS1, hS8, hlt, hge, fun s => ?_, ?_, hra4⟩
  · rw [hm4, hm3, hm2]
  · have hlenTot : (hop3ReadActiveBlock failPc).length = 2 + 3 * 8 + 4 + 9 * 8 + 12 * 7 :=
      hop3ReadActiveBlock_length failPc
    rw [hpa4, hlenTot]
    simpa [aRd, aAct0, List.append_assoc, Nat.add_assoc] using congrArg (fun x => pcAct + x + 12 * 7) hlenBool

private theorem exec_hop3CrossShardBlock {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {pcCross failPc : Nat}
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order)
    (hCrossC' : CodeAt prog pcCross (hop3CrossShardBlock failPc))
    (active : Fin 8 → Goldilocks)
    (f4 : Nat) (st4 : VmState) (hpc4 : st4.pc = pcCross)
    (hActMem : ∀ s : Fin 8, (st4.mem (100 + s.val)).c0 = active s)
    (hr4 : runMicroVmFuel prog pubIo hop3CoreMemSize tape f4 st4 = some true) :
    ∃ (messagesAcc : GoldilocksExt5) (slotRes : Fin 8 → GoldilocksExt5),
      crossShardLogupResidual messagesAcc (fun s => GoldilocksExt5.embed (active s)) slotRes = 0 := by
  have hmemSz : 500 < hop3CoreMemSize := by unfold hop3CoreMemSize; decide
  have hcrossLoop : ∀ (pBase n : Nat) (hn : n ≤ 8) (initAcc : GoldilocksExt5),
      CodeAt prog pBase ((List.range n).flatMap fun s =>
        [ insMoviNat 0, insMovFromR0 1,
          { op := opLoadMem, imm := Goldilocks.ofNat (100 + s) },
          { op := opReadWitExt5 }, { op := opExt5MulR0 },
          { op := opExt5AddMem, imm := Goldilocks.ofNat 130 },
          { op := opStoreMem, imm := Goldilocks.ofNat 130 } ]) →
      ∀ (f : Nat) (st : VmState),
        st.pc = pBase →
        (∀ s : Fin 8, (st.mem (100 + s.val)).c0 = active s) →
        st.mem 130 = initAcc →
        runMicroVmFuel prog pubIo hop3CoreMemSize tape f st = some true →
        ∃ (slotRes : Fin 8 → GoldilocksExt5) (f' : Nat) (st' : VmState),
          st'.pc = pBase + 7 * n ∧
          (∀ s : Fin 8, (st'.mem (100 + s.val)).c0 = active s) ∧
          st'.mem 130 =
            (List.finRange n).foldl (fun acc (k : Fin n) =>
              let s : Fin 8 := ⟨k.val, by omega⟩
              acc + GoldilocksExt5.embed (active s) * slotRes s) initAcc ∧
          runMicroVmFuel prog pubIo hop3CoreMemSize tape f' st' = some true := by
    intro pBase n
    induction n with
    | zero =>
      intro _ initAcc _ f st hpc hact hacc hr
      exact ⟨fun _ => 0, f, st, by simpa using hpc, hact, by simpa using hacc, hr⟩
    | succ k ih =>
      intro hk initAcc hc f st0 hpc0 hact0 hacc0 hr0
      have hsp : ((List.range (k + 1)).flatMap fun s =>
          ([ insMoviNat 0, insMovFromR0 1,
             { op := opLoadMem, imm := Goldilocks.ofNat (100 + s) },
             { op := opReadWitExt5 }, { op := opExt5MulR0 },
             { op := opExt5AddMem, imm := Goldilocks.ofNat 130 },
             { op := opStoreMem, imm := Goldilocks.ofNat 130 } ] : List VmInstr)) =
          ((List.range k).flatMap fun s =>
          ([ insMoviNat 0, insMovFromR0 1,
             { op := opLoadMem, imm := Goldilocks.ofNat (100 + s) },
             { op := opReadWitExt5 }, { op := opExt5MulR0 },
             { op := opExt5AddMem, imm := Goldilocks.ofNat 130 },
             { op := opStoreMem, imm := Goldilocks.ofNat 130 } ] : List VmInstr)) ++
          ([ insMoviNat 0, insMovFromR0 1,
             { op := opLoadMem, imm := Goldilocks.ofNat (100 + k) },
             { op := opReadWitExt5 }, { op := opExt5MulR0 },
             { op := opExt5AddMem, imm := Goldilocks.ofNat 130 },
             { op := opStoreMem, imm := Goldilocks.ofNat 130 } ] : List VmInstr) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hsp] at hc
      obtain ⟨slotPrev, fa, sta, hpca, hactA, haccA, hra⟩ :=
        ih (by omega) initAcc (codeAt_append_left hc) f st0 hpc0 hact0 hacc0 hr0
      have hlenK : ((List.range k).flatMap fun s =>
          ([ insMoviNat 0, insMovFromR0 1,
             { op := opLoadMem, imm := Goldilocks.ofNat (100 + s) },
             { op := opReadWitExt5 }, { op := opExt5MulR0 },
             { op := opExt5AddMem, imm := Goldilocks.ofNat 130 },
             { op := opStoreMem, imm := Goldilocks.ofNat 130 } ] : List VmInstr)).length = 7 * k := by
        simp [List.length_flatMap]; omega
      have hct := codeAt_append_right hc; rw [hlenK] at hct
      have hOrd140 : 140 < Goldilocks.order := by unfold Goldilocks.order; omega
      have hc01 : CodeAt prog (pBase + 7 * k) [ insMoviNat 0, insMovFromR0 1 ] := by
        intro j hj
        have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
        have := hct j (by simp; omega)
        rcases hj' with rfl | rfl <;> simpa using this
      obtain ⟨fb0, stb0, hpb0, ⟨hr1_b0, hmb0⟩, hrb0⟩ := exec_hop3SetR1Zero _ hc01 fa sta hpca trivial hra
      obtain ⟨hs2, h2⟩ := step_of_accept (by simpa [hpb0] using hct 2 (by simp)) hrb0
      rcases h2 with hh | ⟨fb1, stb1, _, hvb1, hrb1⟩; · simp [vmStep, opLoadMem] at hh
      simp only [vmStep, not_le.mpr hs2, ↓reduceIte, opLoadMem, vm_guard52, Bool.false_eq_true,
        hr1_b0, gl_add0_toNat (100 + k) (by omega),
        not_le.mpr (by omega : 100 + k < hop3CoreMemSize), Option.some.injEq, Sum.inr.injEq] at hvb1
      subst hvb1
      obtain ⟨hs3, h3⟩ := step_of_accept (by simpa [hpb0] using hct 3 (by simp)) hrb1
      rcases h3 with hh | ⟨fb2, stb2, _, hvb2, hrb2⟩; · simp [vmStep, opReadWitExt5] at hh
      simp only [vmStep, not_le.mpr hs3, ↓reduceIte, opReadWitExt5, Nat.not_le.mpr (by decide : 0 < 4),
        Option.some.injEq, Sum.inr.injEq] at hvb2
      subst hvb2
      let resK : GoldilocksExt5 := tape.witExt5 (stb0.step + 1)
      obtain ⟨hs4, h4⟩ := step_of_accept (by simpa [hpb0] using hct 4 (by simp)) hrb2
      rcases h4 with hh | ⟨fb3, stb3, _, hvb3, hrb3⟩; · simp [vmStep, opExt5MulR0] at hh
      simp only [vmStep, not_le.mpr hs4, ↓reduceIte, opExt5MulR0, vm_guard52, Bool.false_eq_true,
        Option.some.injEq, Sum.inr.injEq] at hvb3
      subst hvb3
      obtain ⟨hs5, h5⟩ := step_of_accept (by simpa [hpb0] using hct 5 (by simp)) hrb3
      rcases h5 with hh | ⟨fb4, stb4, _, hvb4, hrb4⟩; · simp [vmStep, opExt5AddMem] at hh
      simp only [vmStep, not_le.mpr hs5, ↓reduceIte, opExt5AddMem, vm_guard52, Bool.false_eq_true,
        gl_add0_toNat 130 (by omega),
        not_le.mpr (by omega : 130 < hop3CoreMemSize), Option.some.injEq, Sum.inr.injEq] at hvb4
      subst hvb4
      obtain ⟨hs6, h6⟩ := step_of_accept (by simpa [hpb0] using hct 6 (by simp)) hrb4
      rcases h6 with hh | ⟨fb5, stb5, _, hvb5, hrb5⟩; · simp [vmStep, opStoreMem] at hh
      simp only [vmStep, not_le.mpr hs6, ↓reduceIte, opStoreMem, vm_guard52, Bool.false_eq_true,
        gl_add0_toNat 130 (by omega),
        not_le.mpr (by omega : 130 < hop3CoreMemSize), Option.some.injEq, Sum.inr.injEq] at hvb5
      subst hvb5
      let slotNew : Fin 8 → GoldilocksExt5 := fun s => if s.val == k then resK else slotPrev s
      refine ⟨slotNew, fb5, _, by dsimp only; omega, fun s => ?_, ?_, hrb5⟩
      · have hne : (100 + s.val == 130) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hmb0]
        exact hactA s
      · simp only [beq_self_eq_true, ↓reduceIte, hmb0]
        have hstepEq : (resK.mul (GoldilocksExt5.embed (sta.mem (100 + k)).c0)).add (sta.mem 130) =
            sta.mem 130 + GoldilocksExt5.embed (active ⟨k, by omega⟩) * resK := by
          rw [hactA ⟨k, by omega⟩]
          apply toModel_injective
          rw [ext5_toModel_add, ext5_toModel_mul, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul,
            add_comm, mul_comm]
        rw [hstepEq, haccA]
        have hfr : (List.finRange (k + 1)).foldl
            (fun acc (j : Fin (k + 1)) =>
              acc + GoldilocksExt5.embed (active ⟨j.val, by omega⟩) * slotNew ⟨j.val, by omega⟩) initAcc =
            (List.finRange k).foldl
              (fun acc (j : Fin k) =>
                acc + GoldilocksExt5.embed (active ⟨j.val, by omega⟩) * slotPrev ⟨j.val, by omega⟩) initAcc +
            GoldilocksExt5.embed (active ⟨k, by omega⟩) * resK := by
          have hsp_fr : List.finRange (k + 1) =
              ((List.finRange k).map fun (j : Fin k) => (⟨j.val, by omega⟩ : Fin (k + 1))) ++
              [⟨k, by omega⟩] := by
            apply List.ext_getElem
            · simp
            · intro i hi1 _
              simp only [List.getElem_finRange]
              by_cases hik : i < k
              · rw [List.getElem_append_left (by simp; exact hik)]
                simp
              · have hieq : i = k := by simp at hi1; omega
                subst hieq
                rw [List.getElem_append_right (by simp)]
                simp
          rw [hsp_fr, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
          have hcongr : (List.finRange k).foldl
              (fun acc (j : Fin k) =>
                acc + GoldilocksExt5.embed (active ⟨j.val, by omega⟩) * slotNew ⟨j.val, by omega⟩) initAcc =
              (List.finRange k).foldl
              (fun acc (j : Fin k) =>
                acc + GoldilocksExt5.embed (active ⟨j.val, by omega⟩) * slotPrev ⟨j.val, by omega⟩) initAcc := by
            apply list_foldl_congr
            intro j _ acc
            have hne : (j.val == k) = false := beq_false_of_ne (by omega)
            simp only [slotNew, hne, Bool.false_eq_true, ↓reduceIte]
          dsimp only
          rw [hcongr]
          simp only [slotNew, beq_self_eq_true, ↓reduceIte]
        exact hfr.symm
  unfold hop3CrossShardBlock at hCrossC'
  have pZero := codeAt_append_left hCrossC'
  have cZero := codeAt_append_right pZero
  have pLd   := codeAt_append_left pZero
  have cLd   := codeAt_append_right pLd
  have pLp   := codeAt_append_left pLd
  have cLp   := codeAt_append_right pLp
  have cIni  := codeAt_append_left pLp
  have hOrd140 : 140 < Goldilocks.order := by unfold Goldilocks.order; omega
  have cIni01 : CodeAt prog pcCross [ insMoviNat 0, insMovFromR0 1 ] := by
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
    have := cIni j (by simp; omega)
    rcases hj' with rfl | rfl <;> simpa using this
  obtain ⟨fc0, stc0, hpc_c0, ⟨hr1_c0, hmc0⟩, hrc0⟩ := exec_hop3SetR1Zero _ cIni01 f4 st4 hpc4 trivial hr4
  obtain ⟨hsc2, hc2⟩ := step_of_accept (by simpa [hpc_c0] using cIni 2 (by simp)) hrc0
  rcases hc2 with hh | ⟨fc1, stc1, _, hvc1, hrc1⟩; · simp [vmStep, opReadWitExt5] at hh
  simp only [vmStep, not_le.mpr hsc2, ↓reduceIte, opReadWitExt5, Nat.not_le.mpr (by decide : 0 < 4),
    Option.some.injEq, Sum.inr.injEq] at hvc1
  subst hvc1
  let messagesAcc : GoldilocksExt5 := tape.witExt5 stc0.step
  obtain ⟨hsc3, hc3⟩ := step_of_accept (by simpa [hpc_c0] using cIni 3 (by simp)) hrc1
  rcases hc3 with hh | ⟨fc2, stc2, _, hvc2, hrc2⟩; · simp [vmStep, opStoreMem] at hh
  simp only [vmStep, not_le.mpr hsc3, ↓reduceIte, opStoreMem, vm_guard52, Bool.false_eq_true,
    hr1_c0, gl_add0_toNat 130 (by omega),
    not_le.mpr (by omega : 130 < hop3CoreMemSize), Option.some.injEq, Sum.inr.injEq] at hvc2
  subst hvc2
  obtain ⟨slotRes, fc3, stc3, hpc_c3, _, haccFin, hrc3⟩ :=
    hcrossLoop (pcCross + 4) 8 (le_refl 8) messagesAcc cLp fc2 _ (by dsimp only; omega)
      (fun s => by
        have hne : (100 + s.val == 130) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hmc0]; exact hActMem s)
      (by simp [messagesAcc]) hrc2
  have hlenLp : ([ insMoviNat 0, insMovFromR0 1, { op := opReadWitExt5 },
        { op := opStoreMem, imm := Goldilocks.ofNat 130 } ] ++
      ((List.range 8).flatMap fun s =>
        [ insMoviNat 0, insMovFromR0 1,
          { op := opLoadMem, imm := Goldilocks.ofNat (100 + s) },
          { op := opReadWitExt5 }, { op := opExt5MulR0 },
          { op := opExt5AddMem, imm := Goldilocks.ofNat 130 },
          { op := opStoreMem, imm := Goldilocks.ofNat 130 } ])).length = 4 + 7 * 8 := by
    simp [List.length_flatMap]
  have cLd01 : CodeAt prog (pcCross + 4 + 7 * 8) [ insMoviNat 0, insMovFromR0 1 ] := by
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
    have h := cLd j (by simp; omega)
    rw [hlenLp] at h
    rcases hj' with rfl | rfl <;> simpa [Nat.add_assoc] using h
  obtain ⟨fc4, stc4, hpc_c4, ⟨hr1_c4, hmc4⟩, hrc4⟩ := exec_hop3SetR1Zero _ cLd01 fc3 stc3 hpc_c3 trivial hrc3
  obtain ⟨hsLd, hLd⟩ := step_of_accept (by
    have h := cLd 2 (by simp); rw [hlenLp] at h
    simpa [hpc_c4, Nat.add_assoc] using h) hrc4
  rcases hLd with hh | ⟨fc5, stc5, _, hvLd, hrLd⟩; · simp [vmStep, opLoadMem] at hh
  simp only [vmStep, not_le.mpr hsLd, ↓reduceIte, opLoadMem, vm_guard52, Bool.false_eq_true,
    hr1_c4, gl_add0_toNat 130 (by omega),
    not_le.mpr (by omega : 130 < hop3CoreMemSize), Option.some.injEq, Sum.inr.injEq] at hvLd
  subst hvLd
  have hlenLd : (([ insMoviNat 0, insMovFromR0 1, { op := opReadWitExt5 },
        { op := opStoreMem, imm := Goldilocks.ofNat 130 } ] ++
      ((List.range 8).flatMap fun s =>
        [ insMoviNat 0, insMovFromR0 1,
          { op := opLoadMem, imm := Goldilocks.ofNat (100 + s) },
          { op := opReadWitExt5 }, { op := opExt5MulR0 },
          { op := opExt5AddMem, imm := Goldilocks.ofNat 130 },
          { op := opStoreMem, imm := Goldilocks.ofNat 130 } ])) ++
      [ insMoviNat 0, insMovFromR0 1, { op := opLoadMem, imm := Goldilocks.ofNat 130 } ]).length =
      4 + 7 * 8 + 3 := by
    simp [List.length_flatMap]
  have cZero' : CodeAt prog (pcCross + 4 + 7 * 8 + 3) (asmAssertExt5Zero failPc) := by
    simpa [hlenLd, Nat.add_assoc] using cZero
  obtain ⟨_, _, _, ⟨hAccZero, _, _⟩, _⟩ :=
    exec_asmAssertExt5Zero cZero' hf0 hf1 hfail_lt fc5 _ (by dsimp only; omega) trivial hrLd
  have hCrossZero :
      crossShardLogupResidual messagesAcc (fun s => GoldilocksExt5.embed (active s)) slotRes = 0 := by
    rw [hmc4, haccFin] at hAccZero
    have h0 : GoldilocksExt5.zero = (0 : GoldilocksExt5) := rfl
    rw [h0] at hAccZero
    simpa [crossShardLogupResidual, List.finRange, List.ofFn_succ, List.ofFn_zero,
      List.foldl_cons, List.foldl_nil] using hAccZero
  exact ⟨messagesAcc, slotRes, hCrossZero⟩

/-- **Concrete Bytecode Soundness of `progVerifyBatchV7Core` (ZERO Extra Hypotheses!):**
Whenever the concrete `op = 0..25` ROM `progVerifyBatchV7Core` accepts `(innerVk, claim)` on ANY
witness tape:
1. **`isPinnedAggregationVk innerVk = true`** (one of the 3 frozen `aggregation-v7{,-a,-c}` VKs!),
2. There exists `fri : FriParams` satisfying **`meetsCdhz25FloorHop3 0 fri = true`** (rejecting `mla = 1`!),
3. There exist a unique active shard count `1 ≤ S ≤ 8`, activation flags `active : Fin 8 → Goldilocks`,
   `messagesAcc : GoldilocksExt5`, and `slotRes : Fin 8 → GoldilocksExt5` satisfying exact
   contiguous prefix activation AND **`crossShardLogupResidual messagesAcc (embed ∘ active) slotRes = 0`**! -/
theorem progVerifyBatchV7Core_sound (innerVk claim : Digest64) (maxSteps : Nat) (tape : VmTape)
    (hrun : runMicroVm progVerifyBatchV7Core (hop3PubIoMap innerVk claim)
      hop3CoreMemSize maxSteps tape = some true) :
    isPinnedAggregationVk innerVk = true ∧
    (∃ fri : FriParams, meetsCdhz25FloorHop3 0 fri = true) ∧
    (∃ (S : Nat) (active : Fin 8 → Goldilocks) (messagesAcc : GoldilocksExt5)
       (slotRes : Fin 8 → GoldilocksExt5),
      1 ≤ S ∧ S ≤ hop3MaxShards ∧
      (∀ s : Fin 8, s.val < S → active s = 1) ∧
      (∀ s : Fin 8, S ≤ s.val → active s = 0) ∧
      crossShardLogupResidual messagesAcc (fun s => GoldilocksExt5.embed (active s)) slotRes = 0) := by
  set pubIo := hop3PubIoMap innerVk claim
  have hmemSz : 500 < hop3CoreMemSize := by unfold hop3CoreMemSize; decide
  let sec1 : List VmInstr :=
    asmReadPubDigest 0 0 ++ asmReadPubDigest 4 16 ++ [ insMoviNat 0, insMovFromR0 1 ]
  let pcVk0 := sec1.length
  let vkBlockLen := (asmJumpIfRamEqDigestAt 0 pinnedAggregationV7Vk64 0 0).length
  let pcVk1 := pcVk0 + vkBlockLen
  let pcVk2 := pcVk1 + vkBlockLen
  let pcVkFail := pcVk2 + vkBlockLen
  let pcAfterVk := pcVkFail + 1
  let failPc := pcAfterVk + (hop3ReadFriBlock 0 ++ hop3ReadActiveBlock 0 ++ hop3CrossShardBlock 0).length
  let sec2 : List VmInstr :=
    asmJumpIfRamEqDigestAt 0 pinnedAggregationV7Vk64 pcAfterVk pcVk1 ++
    asmJumpIfRamEqDigestAt 0 pinnedAggregationV7AVk64 pcAfterVk pcVk2 ++
    asmJumpIfRamEqDigestAt 0 pinnedAggregationV7CVk64 pcAfterVk pcVkFail ++
    [ { op := opJmpJalJr, a1 := 0, a2 := 0, imm := Goldilocks.ofNat failPc } ]
  have hcodeFull : CodeAt progVerifyBatchV7Core 0
      (sec1 ++ sec2 ++ hop3ReadFriBlock failPc ++ hop3ReadActiveBlock failPc ++ hop3CrossShardBlock failPc ++
       [ insMoviNat 0, { op := opHaltAccept } ]) := by
    have hEq : progVerifyBatchV7Core = padRomTo8 (sec1 ++ sec2 ++ hop3ReadFriBlock failPc ++ hop3ReadActiveBlock failPc ++
        hop3CrossShardBlock failPc ++ [ insMoviNat 0, { op := opHaltAccept } ]).toArray := by
      unfold progVerifyBatchV7Core
      dsimp only [sec1, sec2, hop3ReadFriBlock, hop3FriS0, hop3FriS1, hop3FriS2, hop3FriS3,
        hop3FriS4, hop3FriS5, hop3FriS6, hop3FriS7, hop3FriS8a, hop3FriS8b, hop3FriS9,
        hop3FriS10, hop3FriS11, hop3FriS12a, hop3FriS12b, hop3ReadActiveBlock,
        hop3CrossShardBlock, failPc, pcAfterVk, pcVkFail, pcVk2, pcVk1, pcVk0, vkBlockLen]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hEq]; exact codeAt_padRomTo8 _
  generalize progVerifyBatchV7Core = prog at hrun hcodeFull
  have hpcVk0_eq : pcVk0 = 234 := by
    simp [pcVk0, sec1, List.length_append, asmReadPubDigest_length]
  have hvkLen_eq : vkBlockLen = 65 := asmJumpIfRamEqDigestAt_length 0 pinnedAggregationV7Vk64 0 0
  have hsec2_len : sec2.length = 196 := by
    simp [sec2, List.length_append, asmJumpIfRamEqDigestAt_length]
  have hfail_eq : failPc = 814 := by
    dsimp only [failPc, pcAfterVk, pcVkFail, pcVk2, pcVk1]
    rw [hpcVk0_eq, hvkLen_eq, List.length_append, List.length_append,
      hop3ReadFriBlock_length, hop3ReadActiveBlock_length, hop3CrossShardBlock_length]
  have hfail_lt : failPc < Goldilocks.order := by
    rw [hfail_eq]; unfold Goldilocks.order; omega
  have hfail_len : (sec1 ++ sec2 ++ hop3ReadFriBlock failPc ++ hop3ReadActiveBlock failPc ++ hop3CrossShardBlock failPc).length = failPc := by
    simp only [List.length_append, hsec2_len, hop3ReadFriBlock_length, hop3ReadActiveBlock_length, hop3CrossShardBlock_length]
    have hs1 : sec1.length = 234 := hpcVk0_eq
    omega
  have hcodeFail : CodeAt prog failPc [ insMoviNat 0, { op := opHaltAccept } ] := by
    have h := codeAt_append_right hcodeFull
    rwa [Nat.zero_add, hfail_len] at h
  have hf0 : prog[failPc]? = some (insMoviNat 0) := by simpa using hcodeFail 0 (by simp)
  have hf1 : prog[failPc + 1]? = some { op := opHaltAccept } := by simpa using hcodeFail 1 (by simp)
  -- Slice sections cleanly
  have hcodeMain := codeAt_append_left hcodeFull
  have hSec1 := codeAt_append_left (codeAt_append_left (codeAt_append_left (codeAt_append_left hcodeMain)))
  have hSec2 := codeAt_append_right (codeAt_append_left (codeAt_append_left (codeAt_append_left hcodeMain)))
  have hFriC := codeAt_append_right (codeAt_append_left (codeAt_append_left hcodeMain))
  have hActC := codeAt_append_right (codeAt_append_left hcodeMain)
  have hCrossC := codeAt_append_right hcodeMain
  -- 1. Execute `sec1`: read `innerVk` & `claim` into RAM `0..31`, set `r1 = 0`!
  have hS1a := codeAt_append_left (codeAt_append_left hSec1)
  have hS1b := codeAt_append_right (codeAt_append_left hSec1)
  have hS1c := codeAt_append_right hSec1
  obtain ⟨f1a, st1a, hpc1a, ⟨_, hInner1, _⟩, hr1a⟩ :=
    exec_asmReadPubDigest (d := innerVk) hS1a hmemSz (by decide) (by unfold Goldilocks.order; omega)
      (fun k hk => by simp [pubIo, hop3PubIoMap, hk]) maxSteps VmState.init rfl trivial hrun
  obtain ⟨f1b, st1b, hpc1b, ⟨_, _, hPres1b⟩, hr1b⟩ :=
    exec_asmReadPubDigest (d := claim) hS1b hmemSz (by decide) (by unfold Goldilocks.order; omega)
      (fun k hk => by
        have h1 : ¬ (4 + k < 4) := by omega
        have h2 : 4 + k < 8 := by omega
        have hs : 4 + k - 4 = k := by omega
        simp [pubIo, hop3PubIoMap, h1, h2, hs]) f1a st1a hpc1a trivial hr1a
  obtain ⟨hs1c0, h1c0⟩ := step_of_accept (by simpa [hpc1b, List.length_append, Nat.add_assoc] using hS1c 0 (by simp)) hr1b
  rcases h1c0 with hh | ⟨f1c, st1c, _, hv1c, hr1c⟩; · simp [insMoviNat, insMovi, vmStep, opAddLin] at hh
  have hst1c : st1c = { st1b with step := st1b.step + 1, pc := (asmReadPubDigest 0 0).length + (asmReadPubDigest 4 16).length + 1, r0 := 0 } := by
    simp only [insMoviNat, insMovi, vmStep, not_le.mpr hs1c0, ↓reduceIte, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), gl_movi_eq, Option.some.injEq, Sum.inr.injEq] at hv1c
    rw [← hv1c, hpc1b]; congr 1
  subst hst1c
  obtain ⟨hs1c1, h1c1⟩ := step_of_accept (by simpa [List.length_append, Nat.add_assoc] using hS1c 1 (by simp)) hr1c
  rcases h1c1 with hh | ⟨f1, st1, _, hv1, hr1⟩; · simp [insMovFromR0, vmStep, opMovFromR0] at hh
  have hst1 : st1 = { st1b with step := st1b.step + 2, pc := pcVk0, r0 := 0, r1 := 0 } := by
    simp only [insMovFromR0, vmStep, not_le.mpr hs1c1, ↓reduceIte, opMovFromR0,
      Nat.not_le.mpr (by decide : 1 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hv1
    rw [← hv1]; simp [pcVk0, sec1, List.length_append]
  subst hst1
  have hInnerRam : ∀ w < 8,
      (st1b.mem (2 * w)).c0 = Goldilocks.ofNat ((digest64Words innerVk)[w]!.toNat % 2 ^ 32) ∧
      (st1b.mem (2 * w + 1)).c0 = Goldilocks.ofNat ((digest64Words innerVk)[w]!.toNat / 2 ^ 32) := by
    intro w hw; rw [hPres1b (2 * w) (by omega) (by omega), hPres1b (2 * w + 1) (by omega) (by omega)]
    simpa using hInner1 w hw
  -- 2. Execute `sec2`: pinned-VK admission (`innerVk ∈ {v7, v7-a, v7-c}`)!
  have hV0 := codeAt_append_left (codeAt_append_left (codeAt_append_left hSec2))
  have hV1 := codeAt_append_right (codeAt_append_left (codeAt_append_left hSec2))
  have hV2 := codeAt_append_right (codeAt_append_left hSec2)
  have hVF := codeAt_append_right hSec2
  have hAfterVk_ord : pcAfterVk < Goldilocks.order := by
    have : pcAfterVk = 430 := by dsimp only [pcAfterVk, pcVkFail, pcVk2, pcVk1]; rw [hpcVk0_eq, hvkLen_eq]
    rw [this]; unfold Goldilocks.order; omega
  have hVk_branch : ∃ (f2 : Nat) (st2 : VmState),
      isPinnedAggregationVk innerVk = true ∧
      st2.pc = pcAfterVk ∧ st2.r1 = 0 ∧ st2.mem = st1b.mem ∧
      runMicroVmFuel prog pubIo hop3CoreMemSize tape f2 st2 = some true := by
    have hV0' : CodeAt prog pcVk0 (asmJumpIfRamEqDigestAt 0 pinnedAggregationV7Vk64 pcAfterVk pcVk1) := by
      simpa [pcVk0] using hV0
    have hV1' : CodeAt prog pcVk1 (asmJumpIfRamEqDigestAt 0 pinnedAggregationV7AVk64 pcAfterVk pcVk2) := by
      simpa [pcVk1, pcVk0, vkBlockLen, asmJumpIfRamEqDigestAt_length] using hV1
    have hV2' : CodeAt prog pcVk2 (asmJumpIfRamEqDigestAt 0 pinnedAggregationV7CVk64 pcAfterVk pcVkFail) := by
      simpa [pcVk2, pcVk1, pcVk0, vkBlockLen, asmJumpIfRamEqDigestAt_length, List.length_append, Nat.add_assoc] using hV2
    have hVk1_ord : pcVk1 < Goldilocks.order := by
      have : pcVk1 = 299 := by dsimp only [pcVk1]; rw [hpcVk0_eq, hvkLen_eq]
      rw [this]; unfold Goldilocks.order; omega
    have hVk2_ord : pcVk2 < Goldilocks.order := by
      have : pcVk2 = 364 := by dsimp only [pcVk2, pcVk1]; rw [hpcVk0_eq, hvkLen_eq]
      rw [this]; unfold Goldilocks.order; omega
    have hVkF_ord : pcVkFail < Goldilocks.order := by
      have : pcVkFail = 429 := by dsimp only [pcVkFail, pcVk2, pcVk1]; rw [hpcVk0_eq, hvkLen_eq]
      rw [this]; unfold Goldilocks.order; omega
    rcases exec_asmJumpIfRamEqDigestAt hV0' (by unfold hop3CoreMemSize; decide)
        (by unfold Goldilocks.order; omega) hAfterVk_ord hVk1_ord
        f1 _ rfl rfl (by simpa using hInnerRam) hr1 with
      ⟨fa, sta, heq, hpc, hr1a', hma, hra⟩ | ⟨fa, sta, hpc, hr1a', hma, hra⟩
    · exact ⟨fa, sta, (isPinnedAggregationVk_iff _).mpr (Or.inl heq), hpc, hr1a', hma, hra⟩
    · rcases exec_asmJumpIfRamEqDigestAt hV1' (by unfold hop3CoreMemSize; decide)
          (by unfold Goldilocks.order; omega) hAfterVk_ord hVk2_ord
          fa sta hpc hr1a' (by rw [hma]; simpa using hInnerRam) hra with
        ⟨fb, stb, heq, hpc', hr1b', hmb, hrb⟩ | ⟨fb, stb, hpc', hr1b', hmb, hrb⟩
      · exact ⟨fb, stb, (isPinnedAggregationVk_iff _).mpr (Or.inr (Or.inl heq)), hpc', hr1b', hmb.trans hma, hrb⟩
      · rcases exec_asmJumpIfRamEqDigestAt hV2' (by unfold hop3CoreMemSize; decide)
            (by unfold Goldilocks.order; omega) hAfterVk_ord hVkF_ord
            fb stb hpc' hr1b' (by rw [hmb, hma]; simpa using hInnerRam) hrb with
          ⟨fc, stc, heq, hpc'', hr1c', hmc, hrc⟩ | ⟨fc, stc, hpc'', _, _, hrc⟩
        · exact ⟨fc, stc, (isPinnedAggregationVk_iff _).mpr (Or.inr (Or.inr heq)), hpc'', hr1c', hmc.trans (hmb.trans hma), hrc⟩
        · exfalso
          have hJ : prog[pcVkFail]? = some { op := opJmpJalJr, a1 := 0, a2 := 0, imm := Goldilocks.ofNat failPc } := by
            have h := hVF 0 (by simp)
            simpa [pcVkFail, pcVk2, pcVk1, pcVk0, vkBlockLen, asmJumpIfRamEqDigestAt_length,
              List.length_append, Nat.add_assoc] using h
          obtain ⟨hsJ, hresJ⟩ := step_of_accept (hpc'' ▸ hJ) hrc
          rcases hresJ with hh | ⟨fd, std, _, hvJ, hrJ⟩
          · simp [vmStep, opJmpJalJr] at hh
          simp only [vmStep, not_le.mpr hsJ, ↓reduceIte, opJmpJalJr, vm_guard422, beq_01_false,
            Bool.false_eq_true, gl_toNat_ofNat_of_lt hfail_lt, Option.some.injEq, Sum.inr.injEq] at hvJ
          exact failTrap_never_accepts hf0 hf1 (by rw [← hvJ]) hrJ
  obtain ⟨f2, st2, hPinnedVk, hpc2, _, _, hr2⟩ := hVk_branch
  -- 3. Execute `hop3ReadFriBlock failPc`: strict `CDHZ25` 128-bit PQ floor!
  have hFri_len : (sec1 ++ sec2).length = pcAfterVk := by
    dsimp only [pcAfterVk, pcVkFail, pcVk2, pcVk1]
    rw [List.length_append, hsec2_len, hvkLen_eq]
  have hFriC' : CodeAt prog pcAfterVk (hop3ReadFriBlock failPc) := by
    rwa [Nat.zero_add, hFri_len] at hFriC
  obtain ⟨fri, f3, st3, hFriFloor, hpc3, hr3⟩ :=
    exec_hop3ReadFriBlock hf0 hf1 hfail_lt hFriC' f2 st2 hpc2 hr2
  -- 4. Execute `hop3ReadActiveBlock failPc`: contiguous `1 ≤ S ≤ 8` shard activation prefix!
  let pcAct := pcAfterVk + (hop3ReadFriBlock failPc).length
  have hAct_len : (sec1 ++ sec2 ++ hop3ReadFriBlock failPc).length = pcAct := by
    dsimp only [pcAct]
    rw [List.length_append, hFri_len]
  have hActC' : CodeAt prog pcAct (hop3ReadActiveBlock failPc) := by
    rwa [Nat.zero_add, hAct_len] at hActC
  obtain ⟨S, active, f4, st4, hS1, hS8, hlt, hge, hActMem, hpc4, hr4⟩ :=
    exec_hop3ReadActiveBlock hf0 hf1 hfail_lt hActC' f3 st3 hpc3 hr3
  -- 5. Execute `hop3CrossShardBlock failPc`: exact `GoldilocksExt5` cross-shard LogUp closure!
  let pcCross := pcAct + (hop3ReadActiveBlock failPc).length
  have hCross_len : (sec1 ++ sec2 ++ hop3ReadFriBlock failPc ++ hop3ReadActiveBlock failPc).length = pcCross := by
    dsimp only [pcCross]
    rw [List.length_append, hAct_len]
  have hCrossC' : CodeAt prog pcCross (hop3CrossShardBlock failPc) := by
    rwa [Nat.zero_add, hCross_len] at hCrossC
  obtain ⟨messagesAcc, slotRes, hCrossZero⟩ :=
    exec_hop3CrossShardBlock hf0 hf1 hfail_lt hCrossC' active f4 st4 hpc4 hActMem hr4
  exact ⟨hPinnedVk, ⟨fri, hFriFloor⟩, ⟨S, active, messagesAcc, slotRes, hS1, hS8, hlt, hge, hCrossZero⟩⟩

/-! ## 5. Top-Level Compositional Soundness Theorems (`hop3_core_air_sound` & `hop3_air_implies_batch_v7_accept`) -/

/-- **Unconditional `CoreChipAir` v2 Soundness for `progVerifyBatchV7Core` (ZERO Extra Hypotheses!):**
Any satisfying `CoreChipAirV2Trace` for `progVerifyBatchV7Core` bound to `(innerVk, claim)`
unconditionally implies:
1. `isPinnedAggregationVk innerVk = true` (one of the 3 frozen `aggregation-v7{,-a,-c}` VKs),
2. `∃ fri, meetsCdhz25FloorHop3 0 fri = true` (strict contractive `CDHZ25` floor, rejecting `mla = 1`),
3. `∃ 1 ≤ S ≤ 8`, contiguous prefix `active`, `messagesAcc`, `slotRes` with exact cross-shard
   LogUp closure `crossShardLogupResidual messagesAcc (embed ∘ active) slotRes = 0`! -/
theorem hop3_core_air_sound (innerVk claim : Digest64)
    (T : CoreChipAirV2Trace progVerifyBatchV7Core
      (hop3PubIoMap innerVk claim)
      (hop3CoreProgramConfigWith blake2bWhirOracle)) :
    isPinnedAggregationVk innerVk = true ∧
    (∃ fri : FriParams, meetsCdhz25FloorHop3 0 fri = true) ∧
    (∃ (S : Nat) (active : Fin 8 → Goldilocks) (messagesAcc : GoldilocksExt5)
       (slotRes : Fin 8 → GoldilocksExt5),
      1 ≤ S ∧ S ≤ hop3MaxShards ∧
      (∀ s : Fin 8, s.val < S → active s = 1) ∧
      (∀ s : Fin 8, S ≤ s.val → active s = 0) ∧
      crossShardLogupResidual messagesAcc (fun s => GoldilocksExt5.embed (active s)) slotRes = 0) := by
  obtain ⟨tape, steps, hrun⟩ := microVm_air_sound T
  exact progVerifyBatchV7Core_sound innerVk claim (steps + 1) tape hrun

/-- **Compositional `Hop 3` → `BatchVerifierV7` / `PureVerifierV7` Soundness (`hop3_air_implies_batch_v7_accept`):**
For ANY pinned `Hop 3` guest program `(prog, cfg)` (e.g. compiled Rust `PROG_VERIFY_BATCH_V7`)
whose Micro-VM acceptance certifies an inner `S ≤ 8`-shard `aggregation-v7` proof `(sys, vkMeta, pb)`
against `(innerVk, claim)`, ANY satisfying `CoreChipAir` v2 trace unconditionally implies:
1. `v7VkDigest64 sys vkMeta = innerVk` and `isPinnedAggregationVk innerVk = true`,
2. `meetsCdhz25FloorHop3 0 sys.fri = true` (strict `CDHZ25` floor, rejecting `mla = 1`),
3. `1 ≤ pb.batch.preamble.headers.size ≤ 8`,
4. `v7ClaimDigest64 (v7BatchClaims pb) = claim`,
5. Unmodified `Cryptix.CertiFRI.Stark.verifyBatchPinned` accepts `(sys, pb)` under `v7BatchInit`,
6. `verifyBatchV7Core sys innerVk claim pb = true`! -/
theorem hop3_air_implies_batch_v7_accept
    {prog : Array VmInstr} {cfg : CoreProgramConfig} {innerVk claim : Digest64}
    (T : CoreChipAirV2Trace prog (hop3PubIoMap innerVk claim) cfg)
    (hProgSound : ∀ tape maxSteps,
      runMicroVm prog (hop3PubIoMap innerVk claim) cfg.memSize maxSteps tape = some true →
      isPinnedAggregationVk innerVk = true ∧
      ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
        (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
          v7InputMmcs.MultiProof v7FriMmcs.MultiProof),
        v7VkDigest64 sys vkMeta = innerVk ∧
        verifyBatchV7Core sys innerVk claim pb = true) :
    isPinnedAggregationVk innerVk = true ∧
    ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
      (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
        v7InputMmcs.MultiProof v7FriMmcs.MultiProof),
      v7VkDigest64 sys vkMeta = innerVk ∧
      meetsCdhz25FloorHop3 0 sys.fri = true ∧
      1 ≤ pb.batch.preamble.headers.size ∧
      pb.batch.preamble.headers.size ≤ hop3MaxShards ∧
      v7ClaimDigest64 (v7BatchClaims pb) = claim ∧
      v7PowWitnessesCanonical sys.fri pb = true ∧
      verifyBatchPinned (decide (1 < sys.fri.maxLogArity))
        v7InputMmcs v7FriMmcs v7BatchChallenger
        (v7BatchInit (v7BatchSeedBytes 0 sys.fri) innerVk) sys pb = true ∧
      verifyBatchV7Core sys innerVk claim pb = true := by
  obtain ⟨tape, steps, hrun⟩ := microVm_air_sound T
  obtain ⟨hPin, sys, vkMeta, pb, hVk, hCore⟩ := hProgSound tape (steps + 1) hrun
  have hUnp := hCore
  unfold verifyBatchV7Core at hUnp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hUnp
  obtain ⟨⟨⟨⟨hFri, hSh0, hSh8⟩, hClm⟩, hPow⟩, hPinned⟩ := hUnp
  exact ⟨hPin, sys, vkMeta, pb, hVk, hFri, hSh0, hSh8, hClm, hPow, hPinned, hCore⟩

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

/-! ## 6. Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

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
info: 'Cryptix.CertiWHIR.Exec.Hop3AirSound.progVerifyBatchV7Core_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms progVerifyBatchV7Core_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop3AirSound.hop3_core_air_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hop3_core_air_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop3AirSound.hop3_air_implies_batch_v7_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop3_air_implies_batch_v7_accept

/--
info: 'Cryptix.CertiWHIR.Exec.Hop3AirSound.p2_1_coreChip_no_sE_no_constExt5Lut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms p2_1_coreChip_no_sE_no_constExt5Lut

end Cryptix.CertiWHIR.Exec.Hop3AirSound
