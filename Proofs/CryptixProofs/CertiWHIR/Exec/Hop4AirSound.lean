import Cryptix.CertiWHIR.Hop4Air
import Cryptix.CertiWHIR.Hop3Air
import CryptixProofs.CertiWHIR.Exec.Ext5AirSound
import CryptixProofs.CertiWHIR.Exec.Blake2b512AirSound
import CryptixProofs.CertiWHIR.Theory.Sumcheck
import CryptixProofs.CertiWHIR.Theory.WhirMCA

/-!
# Soundness & Refinement Proofs for `Cryptix.CertiWHIR.Hop4Air` (`CoreChipAir` v2 & `WhirVerAir`, `WHIR-in-WHIR`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide` Lean 4 soundness proofs for the
`Ix 0.6.0` Option D2 (`WHIR-in-WHIR`) bound `Hop 4` verifier (`whir-d2-interface-spec.md` §1–§8).

### A. Unconditionally Proved Components
1. **Exact Framing, `WhirEnvelopeHeaderV2`, Production Geometry, `root_0`-First, & Public-Statement Binding:**
   - `decodeWhirEnvelopeV2_sound`, `decodeWhirEnvelopeV2_rejects_v1_stub`,
     `decodeWhirEnvelopeV2_rejects_oversized` (`< 560_000` ZK),
     `decodeWhirEnvelopeV2_rejects_oversized_transparent` (`< 512_000` Trans),
     `decodeWhirEnvelopeV2_rejects_reserved_flags`, plus exact Option A (`m_4 = 23`) / `Hop 4a` (`m = 24`)
     production geometry enforcement (`enforceProdGeometry = true`).
   - `unpackAirEnvelope_sound`, `digest64PubIoTuples_toModel_injective`,
     `verifyBoundHop4{Transparent,Zk}For{Prog,WhirVer}With_binds_root0_and_whir`,
     `verifyBoundHop4EnvelopeForWhirVerWith_sound`, `hop4ZkMaskLayout_{22,23}_totalSlots`,
     `hop4ProdParams_zk_layouts_valid`, and kernel-checked Option A `m_4 = 23` `WhirMCA.FullQrom259OK` certs.
2. **Explicitly Quantified Sumcheck, `4`-Ary GKR, Schwartz-Zippel, & ZOOK `ExtraMaskOpening` Semantics (`Fp5Model`):**
   - `hop4_gkr_layer_rbr_sound`, `hop4_outer_air_rbr_sound`, `hop4_shift_batch_rbr_sound`,
     `foldResiduals_schwartz_zippel`, `hop4_gkr_pub_rat_sound`,
     `hop4_pub_io_balance_implies_exact_digests` (`0..11` direct),
     `hop4_bridged_pub_io_balance_implies_exact_digests` (`0..15` bridged `Hop 4b`).
   - `evalMsbSparseWeight_eq_msb_mle`, `verifyWhirZkWithWeightWith_binds_extraMask`,
     `extraMask_betaMask_schwartz_zippel`, `extraMask_zookRho_schwartz_zippel`,
     `zookMaskHypercubeSum_eq_bool_sum`, `addZookSumWeights_inner`, `addZookEvalWeights_inner`,
     `addGkrSpillWeights_inner`, `buildHop4ZkMaskBatch_inner`, and `buildHop4ZkMaskBatch_eta_schwartz_zippel`.
3. **Row-Level Algebraic Soundness & Acyclic DAG-Flow Simulation (`CoreChipAir` v2 & `WhirVerAir` §8):**
   - General acyclic DAG flow extraction (`dag_flow_extract_path`, `dag_flow_covers_range`,
     `mem_chain_step_sound`), unconditional `d_pub` isolation (`dPub_never_touches_statement_io`
     for all `stmtIdx < 16` via `romIoBaseFixed = 0x10000`), `DomH0Lut(32)` soundness
     (`domH0LutTuple_valid_for_all_32`), and P0-1/P0-2 algebraic guard theorems.
   - Exact per-row algebraic soundness of EVERY `CoreChipAir` v2 chip (`sRom`, `sMem`, `dPack`,
     `dChain`, `sCpuAlu`, `sCpuMemExt`, `sCpuIo`) and EVERY `WhirVerAir` §8 chip (`whirVerSubSelector`,
     `ext5DagResiduals`, `sDagAuth`, `whirVerDMerkle`, `fsmMathA`, `fsmMathB`, `fsmMerkle`, `fsmCh`),
     culminating in `microVm_air_sound` and `whirVerAir_sound` (extracting concrete accepting
     `runMicroVm` / `runWhirVerFsm` runs from any satisfying `CoreChipAirV2Trace` / `WhirVerAirTrace`).
4. **Generic Micro-VM Hoare-Logic Gadget Library (`ExecLeads`, `CodeAt`, `asm*`):**
   - Compositional forward-execution lemmas for `runMicroVmFuel` (`execLeads_trans`, `failTrap_never_accepts`,
     and `asm*` read/split/hash/check gadgets).

### B. Explicit Proof Boundaries (Not Yet End-to-End Mechanized)
- **Verifier → Trace Extraction:** `verifyBoundHop4*` acceptance unfolds to `verifyAirSection* = some outer`
  plus `verifyTransparentMultiWith` / `verifyWhirZkWithWeightWith`; extracting a concrete
  `WhirVerAirTrace` / `CoreChipAirV2Trace` (including `Model.Balanced`, `mem_consistent`,
  `WhirVerChRpc`, and ROM/DAG collision-resistance binding) from an accepting WHIR + GKR + sumcheck
  verifier transcript is an explicit soundness boundary.
- **Compiled Guest Schedule Refinement:** The compositional capstone theorems
  (`hop4_air_implies_verifyBoundHop3Transparent`, `hop4_air_implies_verifyTransparentMulti`,
  `hop4_bridge_zk_implies_verifyTransparentMulti`, `hop4_core_air_implies_verifyTransparentMulti`)
  explicitly parameterize over `hScheduleSound` / `h4bSound` / `h4aSound` / `hProgSound`
  asserting that the compiled production `WhirVerConfig` schedule (or Micro-VM ROM) accepts only
  valid inner `Hop 3` / `Hop 4a` envelopes.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
open scoped BigOperators

/-! ## 1. Framing, `WhirEnvelopeHeaderV2`, `root_0`-First, & `TAG_PUB_IO` Injectivity -/

/-- Negative control: `decodeWhirEnvelopeV2` rejects any envelope with `bs.size ≥ 560_000`
when `enforceSizeCap = true` (Option A `#1295` ZK cap `< 560,000 B`). -/
theorem decodeWhirEnvelopeV2_rejects_oversized (bs : ByteArray) (enforceGeom : Bool := true)
    (hbig : hop4MaxEnvelopeBytes ≤ bs.size) :
    decodeWhirEnvelopeV2 bs true enforceGeom = none := by
  unfold decodeWhirEnvelopeV2
  have hnotlt : ¬ (bs.size < hop4EnvelopeHeaderBytes) := by
    unfold hop4EnvelopeHeaderBytes hop4MaxEnvelopeBytes at *; omega
  have hge : bs.size ≥ hop4MaxEnvelopeBytes := hbig
  simp [hnotlt, hge]

/-- Negative control: `decodeWhirEnvelopeV2` rejects any transparent (`F9 04`) envelope with
`bs.size ≥ 512_000` when `enforceSizeCap = true` (strict `< 500 KiB` preserved under Option A!). -/
theorem decodeWhirEnvelopeV2_rejects_oversized_transparent (bs : ByteArray)
    (enforceGeom : Bool := true) (htrans : bs.get! 1 = 0x04)
    (hbig : hop4MaxTransparentEnvelopeBytes ≤ bs.size) :
    decodeWhirEnvelopeV2 bs true enforceGeom = none := by
  unfold decodeWhirEnvelopeV2
  by_cases h1 : bs.size < hop4EnvelopeHeaderBytes
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : bs.size ≥ hop4MaxEnvelopeBytes
    · simp [h2]
    · have h2f : (true && decide (bs.size ≥ hop4MaxEnvelopeBytes)) = false := by simp [h2]
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : bs.get! 0 != 0xF9 || bs.get! 2 != 0x00 || bs.get! 3 != 0x06
      · simp [h3]
      · have hbigT : (true && decide (bs.size ≥ hop4MaxBytesForMode .transparent)) = true := by
          simp [hop4MaxBytesForMode, hbig]
        simp only [h3, Bool.false_eq_true, ↓reduceIte, htrans, beq_self_eq_true, hbigT]

/-- Negative control: `decodeWhirEnvelopeV2` strictly rejects `v1` unbound PCS-only stubs
(`bs.get! 11 = 1`) fail-closed! -/
theorem decodeWhirEnvelopeV2_rejects_v1_stub (bs : ByteArray) (enforce : Bool)
    (enforceGeom : Bool := true) (hv1 : bs.get! 11 = 1) :
    decodeWhirEnvelopeV2 bs enforce enforceGeom = none := by
  unfold decodeWhirEnvelopeV2
  by_cases h1 : bs.size < hop4EnvelopeHeaderBytes
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : enforce = true ∧ bs.size ≥ hop4MaxEnvelopeBytes
    · simp [h2.1, h2.2]
    · have h2b : (enforce && decide (bs.size ≥ hop4MaxEnvelopeBytes)) = false := by
        cases enforce <;> simp_all
      simp only [h2b, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : bs.get! 0 != 0xF9 || bs.get! 2 != 0x00 || bs.get! 3 != 0x06
      · simp [h3]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases hmode : (if (bs.get! 1 == 0x04) = true then some WhirMode.transparent
            else if (bs.get! 1 == 0x05) = true then some WhirMode.zk else none) with
        | none => simp
        | some mode =>
          dsimp only
          by_cases hmcap : (enforce && decide (bs.size ≥ hop4MaxBytesForMode mode)) = true
          · simp [hmcap]
          · simp only [hmcap, Bool.false_eq_true, ↓reduceIte]
            by_cases h5 : (bs.get! 4).toNat != 5
            · simp [h5]
            · simp only [h5, Bool.false_eq_true, ↓reduceIte]
              cases hpre : Hop4Preset.ofUInt8? (bs.get! 5) <;> simp [hv1]

/-- Negative control: `decodeWhirEnvelopeV2` rejects any envelope with reserved `flags` bits `4..7`
nonzero (`(bs.get! 10).toNat ≥ 16`, `whir-d2-interface-spec.md` §8.1). -/
theorem decodeWhirEnvelopeV2_rejects_reserved_flags (bs : ByteArray) (enforce : Bool)
    (enforceGeom : Bool := true) (hflg : 16 ≤ (bs.get! 10).toNat) :
    decodeWhirEnvelopeV2 bs enforce enforceGeom = none := by
  unfold decodeWhirEnvelopeV2
  by_cases h1 : bs.size < hop4EnvelopeHeaderBytes
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : enforce = true ∧ bs.size ≥ hop4MaxEnvelopeBytes
    · simp [h2.1, h2.2]
    · have h2b : (enforce && decide (bs.size ≥ hop4MaxEnvelopeBytes)) = false := by
        cases enforce <;> simp_all
      simp only [h2b, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : bs.get! 0 != 0xF9 || bs.get! 2 != 0x00 || bs.get! 3 != 0x06
      · simp [h3]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases hmode : (if (bs.get! 1 == 0x04) = true then some WhirMode.transparent
            else if (bs.get! 1 == 0x05) = true then some WhirMode.zk else none) with
        | none => simp
        | some mode =>
          dsimp only
          by_cases hmcap : (enforce && decide (bs.size ≥ hop4MaxBytesForMode mode)) = true
          · simp [hmcap]
          · simp only [hmcap, Bool.false_eq_true, ↓reduceIte]
            by_cases h5 : (bs.get! 4).toNat != 5
            · simp [h5]
            · simp only [h5, Bool.false_eq_true, ↓reduceIte]
              cases hpre : Hop4Preset.ofUInt8? (bs.get! 5) with
              | none => simp
              | some preset =>
                dsimp only
                by_cases hv : (bs.get! 11).toNat != 2
                · simp [hv]
                · simp only [hv, Bool.false_eq_true, ↓reduceIte, hflg]

private theorem opt_ite_none_eq_some {α : Type} {b : Bool} {x : Option α} {v : α}
    (h : (if b = true then none else x) = some v) :
    b = false ∧ x = some v := by
  cases b <;> simp_all

/-- Exact soundness of `decodeWhirEnvelopeV2` (Helium QC P2-4): any accepted `v2` envelope obeys
strict mode-specific size caps (`< 512_000` for `.transparent`, `< 560_000` for `.zk` when
`enforceSizeCap = true`), `envelopeVersion = 2`, `extDeg = 5`, `flags < 16` (`flags` bit 3 =
`viaM24Bridge`), exact ZK (`fixedOuterShape = true ∧ saltBytes = 64`) vs transparent
(`saltBytes = 0 ∧ viaM24Bridge = false`) framing, AND exact Option A (`m_4 = 23`) / `Hop 4a`
(`m = 24`) production geometry when `enforceProdGeometry = true`! -/
theorem decodeWhirEnvelopeV2_sound {bs : ByteArray} {enforce enforceGeom : Bool}
    {hdr : WhirEnvelopeHeaderV2} {body : ByteArray}
    (h : decodeWhirEnvelopeV2 bs enforce enforceGeom = some (hdr, body)) :
    hop4EnvelopeHeaderBytes ≤ bs.size ∧
    (enforce = true → bs.size < hop4MaxBytesForMode hdr.mode) ∧
    (bs.get! 11).toNat = 2 ∧
    (bs.get! 4).toNat = 5 ∧
    (bs.get! 10).toNat < 16 ∧
    (hdr.mode = .transparent → hdr.saltBytes = 0 ∧ hdr.viaM24Bridge = false) ∧
    (hdr.mode = .zk → hdr.fixedOuterShape = true ∧ hdr.saltBytes = 64) ∧
    (enforceGeom = true →
      (hdr.mode = .zk →
        hdr.logN = 23 ∧ hdr.numCols = 20 ∧
        hdr.queryPowBits = match hdr.preset with | .v7J => 32 | .cdhz25 => 34) ∧
      (hdr.mode = .transparent →
        hdr.numCols = 20 ∧ hdr.viaM24Bridge = false ∧
        ((hdr.logN = 23 ∧ hdr.queryPowBits = 28) ∨ (hdr.logN = 24 ∧ hdr.queryPowBits = 32)))) ∧
    body = bs.extract hop4EnvelopeHeaderBytes bs.size := by
  unfold decodeWhirEnvelopeV2 at h
  by_cases hsz : bs.size < hop4EnvelopeHeaderBytes
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsz)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hsz)] at h
  by_cases hcap : (enforce && decide (bs.size ≥ hop4MaxEnvelopeBytes)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcap)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcap)] at h
  dsimp only at h
  by_cases hmag : (bs.get! 0 != 0xF9 || bs.get! 2 != 0x00 || bs.get! 3 != 0x06) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hmag)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hmag)] at h
  cases hmode : (if (bs.get! 1 == 0x04) = true then some WhirMode.transparent
      else if (bs.get! 1 == 0x05) = true then some WhirMode.zk else none) with
  | none => rw [hmode] at h; cases h
  | some mode =>
    rw [hmode] at h; dsimp only at h
    by_cases hmcap : (enforce && decide (bs.size ≥ hop4MaxBytesForMode mode)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hmcap)] at h; cases h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hmcap)] at h
    by_cases hext : ((bs.get! 4).toNat != 5) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hext)] at h; cases h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hext)] at h
    cases hpre : Hop4Preset.ofUInt8? (bs.get! 5) with
    | none => rw [hpre] at h; cases h
    | some preset =>
      rw [hpre] at h; dsimp only at h
      by_cases hver : ((bs.get! 11).toNat != 2) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hver)] at h; cases h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hver)] at h
      by_cases hflg : (bs.get! 10).toNat ≥ 16
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hflg)] at h; cases h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hflg)] at h
      cases htier : Hop3Tier.ofBits? (((bs.get! 10).toNat / 2) % 4) with
      | none => rw [htier] at h; cases h
      | some tier =>
        rw [htier] at h; dsimp only at h
        have hmcap_lt : enforce = true → bs.size < hop4MaxBytesForMode mode := fun he => by
          simp only [he, Bool.true_and, decide_eq_true_eq, not_le] at hmcap; exact hmcap
        have ⟨hfailF, h⟩ := opt_ite_none_eq_some h
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hfailF
        rcases hfailF with ⟨hge1, hmo1⟩
        cases hivk : readDigest64At bs 13 with
        | none => rw [hivk] at h; cases h
        | some innerVk =>
          cases hclm : readDigest64At bs 77 with
          | none => rw [hivk, hclm] at h; cases h
          | some claim =>
            rw [hivk, hclm] at h
            dsimp only at h
            injection h with hp
            rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
            refine ⟨Nat.le_of_not_lt hsz, hmcap_lt,
              by simpa using hver, by simpa using hext, Nat.lt_of_not_ge hflg,
              ?_, ?_, ?_, rfl⟩
            · intro hmt
              subst hmt
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hmo1
              exact ⟨hmo1.1, hmo1.2⟩
            · intro hmz
              subst hmz
              simp only [Bool.and_eq_true, beq_iff_eq] at hmo1
              exact ⟨by simpa using hmo1.1, hmo1.2⟩
            · intro heg
              simp only [heg, ↓reduceIte] at hge1
              constructor
              · intro hmz
                subst hmz
                simp only [Bool.and_eq_true, beq_iff_eq] at hge1
                exact ⟨hge1.1.1, hge1.1.2, hge1.2⟩
              · intro hmt
                subst hmt
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                  Bool.not_eq_true'] at hge1
                exact ⟨hge1.1.1, hge1.1.2, hge1.2⟩

/-- Exact characterization of `unpackAirEnvelope` framing. -/
theorem unpackAirEnvelope_sound {env : ByteArray} {mode : WhirMode} {air whir : ByteArray}
    (h : unpackAirEnvelope env mode = some (air, whir)) :
    8 ≤ env.size ∧
    env.extract 0 4 = mode.headerPrefix ∧
    ∃ airLen : Nat,
      4 ≤ airLen ∧
      8 + (airLen - 4) ≤ env.size ∧
      air = mode.headerPrefix ++ env.extract 8 (8 + (airLen - 4)) ∧
      whir = mode.headerPrefix ++ env.extract (8 + (airLen - 4)) env.size := by
  unfold unpackAirEnvelope at h
  by_cases h8 : env.size < 8
  · simp [h8] at h
  simp only [h8, ↓reduceIte] at h
  by_cases hhdr : env.extract 0 4 != mode.headerPrefix
  · simp [hhdr] at h
  simp only [hhdr, Bool.false_eq_true, ↓reduceIte] at h
  set airLen := (env.get! 4).toNat + 256 * (env.get! 5).toNat +
    65536 * (env.get! 6).toNat + 16777216 * (env.get! 7).toNat
  by_cases h4 : airLen < 4
  · simp [h4] at h
  simp only [h4, ↓reduceIte] at h
  by_cases hlen : env.size < 8 + (airLen - 4)
  · simp [hlen] at h
  simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  have heq : env.extract 0 4 = mode.headerPrefix := by simpa using hhdr
  exact ⟨Nat.le_of_not_lt h8, heq, airLen, Nat.le_of_not_lt h4, Nat.le_of_not_lt hlen,
    by rw [heq], by rw [heq]⟩

/-- **Zero-Wraparound Injectivity of `u32`-Limb `TAG_PUB_IO` Encoding (`whir-d2-interface-spec.md` §3.2):**
Every `Digest64` encodes injectively into `4` `TAG_PUB_IO` tuples of `4` exact `u32` limbs
in `GoldilocksExt5` (and `Fp5Model`) because every `u32` limb is `< 2^32 < Goldilocks.order`! -/
theorem digest64PubIoTuples_toModel_injective (baseIdx : Nat) (d1 d2 : Digest64)
    (h : (digest64PubIoTuples baseIdx d1).map (List.map GoldilocksExt5.toModel) =
         (digest64PubIoTuples baseIdx d2).map (List.map GoldilocksExt5.toModel)) :
    d1 = d2 := by
  have hword : ∀ a b : UInt64,
      GoldilocksExt5.toModel (ext5OfNat (a.toNat % 2 ^ 32)) =
        GoldilocksExt5.toModel (ext5OfNat (b.toNat % 2 ^ 32)) →
      GoldilocksExt5.toModel (ext5OfNat (a.toNat / 2 ^ 32)) =
        GoldilocksExt5.toModel (ext5OfNat (b.toNat / 2 ^ 32)) →
      a = b := by
    intro a b hlo hhi
    have hp : 2 ^ 32 < Goldilocks.order := by unfold Goldilocks.order; omega
    have hnatEq : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 →
        GoldilocksExt5.toModel (ext5OfNat x) = GoldilocksExt5.toModel (ext5OfNat y) → x = y := by
      intro x y hx hy hxy
      rw [toModel_ext5OfNat, toModel_ext5OfNat] at hxy
      have hc0 : (x : GoldilocksField) = (y : GoldilocksField) := by
        have h1 : (x : Fp5Model) = Fp5Model.embed (x : GoldilocksField) :=
          (map_natCast Fp5Model.embedHom x).symm
        have h2 : (y : Fp5Model) = Fp5Model.embed (y : GoldilocksField) :=
          (map_natCast Fp5Model.embedHom y).symm
        rw [h1, h2] at hxy
        exact congrArg Fp5Model.c0 hxy
      have hv := congrArg ZMod.val hc0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact hv
    have ha_hi : a.toNat / 2 ^ 32 < 2 ^ 32 := by
      have := a.toNat_lt; have : UInt64.size = 2 ^ 64 := rfl; omega
    have hb_hi : b.toNat / 2 ^ 32 < 2 ^ 32 := by
      have := b.toNat_lt; have : UInt64.size = 2 ^ 64 := rfl; omega
    have hlo' := hnatEq _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hlo
    have hhi' := hnatEq _ _ ha_hi hb_hi hhi
    exact UInt64.toNat_inj.mp (by omega)
  have hslot : ∀ k : Fin 4,
      ((digest64PubIoTuples baseIdx d1)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel =
      ((digest64PubIoTuples baseIdx d2)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel := fun k => by
    have hget := congrArg (fun arr => arr[k.val]?) h
    simp only [Array.getElem?_map,
      Array.getElem?_eq_getElem (by simp [digest64PubIoTuples] : k.val < (digest64PubIoTuples baseIdx d1).size),
      Array.getElem?_eq_getElem (by simp [digest64PubIoTuples] : k.val < (digest64PubIoTuples baseIdx d2).size),
      Option.map_some, Option.some.injEq] at hget
    exact hget
  have hk0 := hslot 0; have hk1 := hslot 1; have hk2 := hslot 2; have hk3 := hslot 3
  simp only [digest64PubIoTuples, Array.getElem_ofFn, List.map_cons, List.map_nil,
    List.cons.injEq, and_true] at hk0 hk1 hk2 hk3
  cases d1; cases d2
  simp only [Digest64.mk.injEq]
  exact ⟨hword _ _ hk0.2.1 hk0.2.2.1, hword _ _ hk0.2.2.2.1 hk0.2.2.2.2,
         hword _ _ hk1.2.1 hk1.2.2.1, hword _ _ hk1.2.2.2.1 hk1.2.2.2.2,
         hword _ _ hk2.2.1 hk2.2.2.1, hword _ _ hk2.2.2.2.1 hk2.2.2.2.2,
         hword _ _ hk3.2.1 hk3.2.2.1, hword _ _ hk3.2.2.2.1 hk3.2.2.2.2⟩

/-- Exact executable binding theorem for `verifyBoundHop4TransparentForProgWith`:
acceptance validates `cfg.isValid`, binds `root_0`, `hop4PubIoBytes`, `hop4SignedPubEntries`,
and invokes unmodified `Cryptix.CertiWHIR.verifyTransparentMultiWith`. -/
theorem verifyBoundHop4TransparentForProgWith_binds_root0_and_whir (H : WhirHashOracle)
    (cfg : CoreProgramConfig) (p : WhirParams)
    (innerVk claim hop3Vk : Digest64) (env : ByteArray)
    (h : verifyBoundHop4TransparentForProgWith H cfg p innerVk claim hop3Vk env = true) :
    p.mode = .transparent ∧ p.shapeValid = true ∧ p.numCols = 20 ∧ cfg.isValid = true ∧
    ∃ (airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      unpackAirEnvelope env .transparent = some (airSection, whirBody) ∧
      verifyAirSectionTransparentWith H p
        (hop4PubIoBytes innerVk claim hop3Vk)
        (hop4SignedPubEntries cfg innerVk claim hop3Vk) airSection = some outer ∧
      extractWhirRoot0 whirBody = some outer.root0 ∧
      Cryptix.CertiWHIR.verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody = true := by
  unfold verifyBoundHop4TransparentForProgWith at h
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

/-- Exact executable binding theorem for `verifyBoundHop4TransparentForWhirVerWith` (`§8 WhirVerAir`):
acceptance validates `cfg.isValid`, binds `root_0`, `hop4PubIoBytesOpt`, `hop4WhirVerSignedPubEntriesOpt`,
and invokes unmodified `Cryptix.CertiWHIR.verifyTransparentMultiWith`. -/
theorem verifyBoundHop4TransparentForWhirVerWith_binds_root0_and_whir (H : WhirHashOracle)
    (cfg : WhirVerConfig) (p : WhirParams)
    (innerVk claim hop3Vk : Digest64) (env : ByteArray)
    (hop4aVk? : Option Digest64 := none)
    (h : verifyBoundHop4TransparentForWhirVerWith H cfg p innerVk claim hop3Vk env hop4aVk? = true) :
    p.mode = .transparent ∧ p.shapeValid = true ∧ p.numCols = 20 ∧ cfg.isValid = true ∧
    ∃ (airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      unpackAirEnvelope env .transparent = some (airSection, whirBody) ∧
      verifyWhirVerAirSectionTransparentWith H cfg.phaseTable p
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) airSection = some outer ∧
      extractWhirRoot0 whirBody = some outer.root0 ∧
      Cryptix.CertiWHIR.verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody = true := by
  unfold verifyBoundHop4TransparentForWhirVerWith at h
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

/-- Production compiled-table specialization of `verifyBoundHop4TransparentForWhirVerWith_binds_root0_and_whir`
(Helium QC P0-1 / P1-2 / P1-3: uses real compiled `WhirVerTables.prodWhirVerConfigFor`). -/
theorem verifyBoundHop4TransparentWith_binds_root0_and_whir (H : WhirHashOracle)
    (tier : Hop3Tier) (preset : Hop4Preset) (p : WhirParams)
    (innerVk claim hop3Vk : Digest64) (env : ByteArray)
    (hop4aVk? : Option Digest64 := none)
    (h : verifyBoundHop4TransparentWith H tier preset p innerVk claim hop3Vk env hop4aVk? = true) :
    let cfg := WhirVerTables.prodWhirVerConfigFor hop4aVk?.isSome tier preset
    p.mode = .transparent ∧ p.shapeValid = true ∧ p.numCols = 20 ∧
    ∃ (airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      unpackAirEnvelope env .transparent = some (airSection, whirBody) ∧
      verifyWhirVerAirSectionTransparentWith H cfg.phaseTable p
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)
        airSection = some outer ∧
      extractWhirRoot0 whirBody = some outer.root0 ∧
      Cryptix.CertiWHIR.verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody = true := by
  have ⟨h1, h2, h3, _, rest⟩ :=
    verifyBoundHop4TransparentForWhirVerWith_binds_root0_and_whir H
      (WhirVerTables.prodWhirVerConfigFor hop4aVk?.isSome tier preset)
      p innerVk claim hop3Vk env hop4aVk? h
  exact ⟨h1, h2, h3, rest⟩

/-- Exact executable binding theorem for `verifyBoundHop4ZkForProgWith`:
acceptance validates `cfg.isValid` and `Hop4ZkMaskLayout`, binds `root_0`, `hop4PubIoBytes`,
`hop4SignedPubEntries`, and verifies `whirBody` with `verifyWhirZkWithWeightWith`. -/
theorem verifyBoundHop4ZkForProgWith_binds_root0_and_whir (H : WhirHashOracle)
    (cfg : CoreProgramConfig) (p : WhirParams)
    (innerVk claim hop3Vk : Digest64) (env : ByteArray)
    (h : verifyBoundHop4ZkForProgWith H cfg p innerVk claim hop3Vk env = true) :
    cfg.isValid = true ∧
    ∃ (layout : Hop4ZkMaskLayout) (airSection whirBody : ByteArray)
      (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
      validateHop4ZkLayout p = some layout ∧
      unpackAirEnvelope env .zk = some (airSection, whirBody) ∧
      verifyAirSectionZkWith H p layout
        (hop4PubIoBytes innerVk claim hop3Vk)
        (hop4SignedPubEntries cfg innerVk claim hop3Vk) airSection = some outer ∧
      verifyWhirZkWithWeightWith H p outer.zWhir outer.targetsExt (some outer.extraMask) whirBody =
        some (outer.root0, maskT) := by
  unfold verifyBoundHop4ZkForProgWith at h
  rcases Option.isSome_iff_exists.mp h with ⟨_, hrun⟩
  by_cases hcfg : !cfg.isValid
  · simp [hcfg] at hrun
  simp only [hcfg, Bool.false_eq_true, ↓reduceIte] at hrun
  rcases Option.bind_eq_some_iff.mp hrun with ⟨layout, hlay, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨airSection, whirBody⟩, hunp, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨outer, hair, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨whirRoot0, maskT⟩, hwhir, hrun⟩
  by_cases hreq : whirRoot0 != outer.root0
  · simp [hreq] at hrun
  have hrootEq : whirRoot0 = outer.root0 := by simpa using hreq
  subst hrootEq
  exact ⟨by cases hc : cfg.isValid <;> simp_all,
    layout, airSection, whirBody, outer, maskT, hlay, hunp, hair, hwhir⟩

/-- Exact executable binding theorem for `verifyBoundHop4ZkForWhirVerWith` (`§8 WhirVerAir`). -/
theorem verifyBoundHop4ZkForWhirVerWith_binds_root0_and_whir (H : WhirHashOracle)
    (cfg : WhirVerConfig) (p : WhirParams)
    (innerVk claim hop3Vk : Digest64) (env : ByteArray)
    (hop4aVk? : Option Digest64 := none)
    (h : verifyBoundHop4ZkForWhirVerWith H cfg p innerVk claim hop3Vk env hop4aVk? = true) :
    cfg.isValid = true ∧
    ∃ (layout : Hop4ZkMaskLayout) (airSection whirBody : ByteArray)
      (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
      validateHop4ZkLayout p = some layout ∧
      unpackAirEnvelope env .zk = some (airSection, whirBody) ∧
      verifyWhirVerAirSectionZkWith H cfg.phaseTable p layout
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) airSection = some outer ∧
      verifyWhirZkWithWeightWith H p outer.zWhir outer.targetsExt (some outer.extraMask) whirBody =
        some (outer.root0, maskT) := by
  unfold verifyBoundHop4ZkForWhirVerWith at h
  rcases Option.isSome_iff_exists.mp h with ⟨_, hrun⟩
  by_cases hcfg : !cfg.isValid
  · simp [hcfg] at hrun
  simp only [hcfg, Bool.false_eq_true, ↓reduceIte] at hrun
  rcases Option.bind_eq_some_iff.mp hrun with ⟨layout, hlay, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨airSection, whirBody⟩, hunp, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨outer, hair, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨whirRoot0, maskT⟩, hwhir, hrun⟩
  by_cases hreq : whirRoot0 != outer.root0
  · simp [hreq] at hrun
  have hrootEq : whirRoot0 = outer.root0 := by simpa using hreq
  subst hrootEq
  exact ⟨by cases hc : cfg.isValid <;> simp_all,
    layout, airSection, whirBody, outer, maskT, hlay, hunp, hair, hwhir⟩

/-- Production compiled-table specialization of `verifyBoundHop4ZkForWhirVerWith_binds_root0_and_whir`
(Helium QC P0-1 / P1-2 / P1-3: uses real compiled `WhirVerTables.prodWhirVerConfigFor`). -/
theorem verifyBoundHop4ZkWith_binds_root0_and_whir (H : WhirHashOracle)
    (tier : Hop3Tier) (preset : Hop4Preset) (p : WhirParams)
    (innerVk claim hop3Vk : Digest64) (env : ByteArray)
    (hop4aVk? : Option Digest64 := none)
    (h : verifyBoundHop4ZkWith H tier preset p innerVk claim hop3Vk env hop4aVk? = true) :
    let cfg := WhirVerTables.prodWhirVerConfigFor hop4aVk?.isSome tier preset
    ∃ (layout : Hop4ZkMaskLayout) (airSection whirBody : ByteArray)
      (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
      validateHop4ZkLayout p = some layout ∧
      unpackAirEnvelope env .zk = some (airSection, whirBody) ∧
      verifyWhirVerAirSectionZkWith H cfg.phaseTable p layout
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)
        airSection = some outer ∧
      verifyWhirZkWithWeightWith H p outer.zWhir outer.targetsExt (some outer.extraMask) whirBody =
        some (outer.root0, maskT) :=
  (verifyBoundHop4ZkForWhirVerWith_binds_root0_and_whir H
    (WhirVerTables.prodWhirVerConfigFor hop4aVk?.isSome tier preset)
    p innerVk claim hop3Vk env hop4aVk? h).2

/-- All 9 production compiled `(viaM24Bridge, hop3Tier, preset)` `WhirVerConfig`s pass `isValid`! -/
theorem prodWhirVerConfigFor_valid (viaM24Bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset) :
    (WhirVerTables.prodWhirVerConfigFor viaM24Bridge tier preset).isValid = true := by
  have hmk : ∀ (d : Digest64) (dl ms : Nat) (pt : Array PhaseEntry) (n : Nat),
      pt.size = n →
      (dl >= 8 && dl % 8 == 0 && dl < fsmHaltSentinel && ms >= 1 && ms <= 65536 &&
       n >= 1 && n <= phaseLutSize) = true →
      ({ innerDagDigest64 := d, dagLen := dl, memSize := ms, phaseTable := pt } : WhirVerConfig).isValid = true := by
    intro d dl ms pt n hsz hok
    unfold WhirVerConfig.isValid
    rw [hsz]; exact hok
  cases viaM24Bridge <;> cases tier <;> cases preset
  · exact hmk _ _ _ _ 2000 WhirVerTables.whirVerPhaseTable_direct_s8_size (by decide)
  · exact hmk _ _ _ _ 2000 WhirVerTables.whirVerPhaseTable_direct_s8_size (by decide)
  · exact hmk _ _ _ _ 2000 WhirVerTables.whirVerPhaseTable_direct_s1_size (by decide)
  · exact hmk _ _ _ _ 2000 WhirVerTables.whirVerPhaseTable_direct_s1_size (by decide)
  · exact hmk _ _ _ _ 2000 WhirVerTables.whirVerPhaseTable_direct_s5_size (by decide)
  · exact hmk _ _ _ _ 2000 WhirVerTables.whirVerPhaseTable_direct_s5_size (by decide)
  · exact hmk _ _ _ _ 2006 WhirVerTables.whirVerPhaseTable_bridged_s5_v7J_size (by decide)
  · exact hmk _ _ _ _ 2006 WhirVerTables.whirVerPhaseTable_bridged_s5_v7J_size (by decide)
  · exact hmk _ _ _ _ 2006 WhirVerTables.whirVerPhaseTable_bridged_s1_v7J_size (by decide)
  · exact hmk _ _ _ _ 2006 WhirVerTables.whirVerPhaseTable_bridged_s1_v7J_size (by decide)
  · exact hmk _ _ _ _ 2006 WhirVerTables.whirVerPhaseTable_bridged_s5_v7J_size (by decide)
  · exact hmk _ _ _ _ 2006 WhirVerTables.whirVerPhaseTable_bridged_s5_v7J_size (by decide)

/-- **Helium QC P1-3 Closure:** All 5 §8.7 pinned production `romDigest64` / `innerDagDigest64`
digests (`Hop 3 cdhz25`, `Hop 4 Shard1/Shards5/Shards8`, `Hop 4b m24-bridge`) match their exact
frozen §8.7 little-endian `UInt64` words byte-for-byte, and `Hop3Air.pinnedHop3Cdhz25RomDigest64`
equals `WhirVerTables.hop3Cdhz25ProgRomDigest64`! -/
theorem pinned_section_8_7_digests_match_hex :
    Hop3Air.pinnedHop3Cdhz25RomDigest64 = WhirVerTables.hop3Cdhz25ProgRomDigest64 ∧
    WhirVerTables.hop3Cdhz25ProgRomDigest64 =
      ⟨0xb1939eafc72c3159, 0xb23fd315cb5ca901, 0x5b295bf3bf8e8f0e, 0xe6b31ea1e0be81b0,
       0x877da4bb68cdfd5c, 0xe6b4d70e94b6375c, 0x95454fe4c06e1854, 0x9bdb5bc8b8e7eeaa⟩ ∧
    WhirVerTables.hop4DirectConfig_s1.innerDagDigest64 =
      ⟨0x1b3facceb82236a7, 0xa8b5145fcf176654, 0x9f6183b010018852, 0xed961dd49cc27ed2,
       0xf368b6d9edc02a98, 0x22ab268244ae494e, 0x4325df7ddc9a7c82, 0x6de146dad8ab9792⟩ ∧
    WhirVerTables.hop4DirectConfig_s5.innerDagDigest64 =
      ⟨0x915bce19d9574593, 0xed446ba78f389130, 0xac687690dc6c09d5, 0x6716f70918840d57,
       0x49aa76d485097ead, 0xcd5e0bce7a37039f, 0x5d47740cf606d108, 0x24c3104d3a6902d0⟩ ∧
    WhirVerTables.hop4DirectConfig_s8.innerDagDigest64 =
      ⟨0xbc8d9e2ee8b95bb7, 0x03bac66a5efe7377, 0x1e749b826913792f, 0xf45294393dc9ebf3,
       0x35b8e1e3279daf73, 0x60ca175c92d3d730, 0xfe71d3afa1d875da, 0x0ae139a36acb9c6f⟩ ∧
    WhirVerTables.hop4BridgedConfig_s8_v7J.innerDagDigest64 =
      ⟨0x852315f39ae8172b, 0x295dd5745c2225d5, 0x6a6f7245efd31eab, 0x679e453d2ebee0bb,
       0xf9a5247e4a9229f1, 0xf70cae1e87fb8669, 0x454a0f6a6ec74e8d, 0xe9c8cb6cb36ba97d⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact Option A (`m_4 = 23`, `#1295` / `#1298`) `WhirVerAir` full-envelope soundness theorem:
acceptance by `verifyBoundHop4EnvelopeForWhirVerWith` enforces strict mode caps
(`< 512_000 B` for `.transparent`, `< 560_000 B` for `.zk`), `envelopeVersion = 2`,
exact `(expectedInnerVk, expectedClaim, hop3VkDigest64With H, hop4aVkOptForHeaderWith H hdr)`
binding (`208 B` direct / `272 B` bridged), and dispatches to `hop4ParamsForHeader hdr`! -/
theorem verifyBoundHop4EnvelopeForWhirVerWith_sound (H : WhirHashOracle)
    (cfgOfHeader : WhirEnvelopeHeaderV2 → WhirVerConfig)
    (expectedInnerVk expectedClaim : Digest64) (envelope : ByteArray)
    (h : verifyBoundHop4EnvelopeForWhirVerWith H cfgOfHeader expectedInnerVk expectedClaim envelope = true) :
    hop4EnvelopeHeaderBytes ≤ envelope.size ∧
    ∃ (hdr : WhirEnvelopeHeaderV2) (innerBody : ByteArray),
      envelope.size < hop4MaxBytesForMode hdr.mode ∧
      decodeWhirEnvelopeV2 envelope true = some (hdr, innerBody) ∧
      hdr.innerVkDigest64 = expectedInnerVk ∧
      hdr.claimDigest64 = expectedClaim ∧
      (let hop3Vk := hop3VkDigest64With H (hop3TierParams hdr.hop3Tier) expectedInnerVk
       let hop4aVk? := hop4aVkOptForHeaderWith H hdr
       (hdr.mode = .transparent →
         verifyBoundHop4TransparentForWhirVerWith H (cfgOfHeader hdr) (hop4ParamsForHeader hdr)
           expectedInnerVk expectedClaim hop3Vk innerBody hop4aVk? = true) ∧
       (hdr.mode = .zk →
         verifyBoundHop4ZkForWhirVerWith H (cfgOfHeader hdr) (hop4ParamsForHeader hdr)
           expectedInnerVk expectedClaim hop3Vk innerBody hop4aVk? = true)) := by
  unfold verifyBoundHop4EnvelopeForWhirVerWith at h
  rcases Option.isSome_iff_exists.mp h with ⟨_, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨hdr, innerBody⟩, hdec, hrun⟩
  have ⟨hmin, hcap, _, _, _, _, _, _, _⟩ := decodeWhirEnvelopeV2_sound hdec
  by_cases hdig : hdr.innerVkDigest64 != expectedInnerVk || hdr.claimDigest64 != expectedClaim
  · simp [hdig] at hrun
  simp only [hdig, Bool.false_eq_true, ↓reduceIte] at hrun
  by_cases hgeom : hdr.logN != (hop4ParamsForHeader hdr).logNumRows ||
      hdr.queryPowBits != (hop4ParamsForHeader hdr).queryPowBits ||
      hdr.numCols != (hop4ParamsForHeader hdr).numCols ||
      hdr.saltBytes != (hop4ParamsForHeader hdr).zkSaltBytes
  · simp [hgeom] at hrun
  simp only [hgeom, Bool.false_eq_true, ↓reduceIte] at hrun
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hdig
  refine ⟨hmin, hdr, innerBody, hcap rfl, hdec, hdig.1, hdig.2, ?_, ?_⟩
  · intro hm
    rw [hm] at hrun; dsimp only at hrun
    by_cases hok : verifyBoundHop4TransparentForWhirVerWith H (cfgOfHeader hdr)
        (hop4ParamsForHeader hdr) expectedInnerVk expectedClaim
        (hop3VkDigest64With H (hop3TierParams hdr.hop3Tier) expectedInnerVk) innerBody
        (hop4aVkOptForHeaderWith H hdr) = true
    · exact hok
    · have hokf : verifyBoundHop4TransparentForWhirVerWith H (cfgOfHeader hdr)
          (hop4ParamsForHeader hdr) expectedInnerVk expectedClaim
          (hop3VkDigest64With H (hop3TierParams hdr.hop3Tier) expectedInnerVk) innerBody
          (hop4aVkOptForHeaderWith H hdr) = false := by
        cases h0 : verifyBoundHop4TransparentForWhirVerWith H (cfgOfHeader hdr)
          (hop4ParamsForHeader hdr) expectedInnerVk expectedClaim
          (hop3VkDigest64With H (hop3TierParams hdr.hop3Tier) expectedInnerVk) innerBody
          (hop4aVkOptForHeaderWith H hdr) <;> simp_all
      simp [hokf] at hrun
  · intro hm
    rw [hm] at hrun; dsimp only at hrun
    by_cases hok : verifyBoundHop4ZkForWhirVerWith H (cfgOfHeader hdr)
        (hop4ParamsForHeader hdr) expectedInnerVk expectedClaim
        (hop3VkDigest64With H (hop3TierParams hdr.hop3Tier) expectedInnerVk) innerBody
        (hop4aVkOptForHeaderWith H hdr) = true
    · exact hok
    · have hokf : verifyBoundHop4ZkForWhirVerWith H (cfgOfHeader hdr)
          (hop4ParamsForHeader hdr) expectedInnerVk expectedClaim
          (hop3VkDigest64With H (hop3TierParams hdr.hop3Tier) expectedInnerVk) innerBody
          (hop4aVkOptForHeaderWith H hdr) = false := by
        cases h0 : verifyBoundHop4ZkForWhirVerWith H (cfgOfHeader hdr)
          (hop4ParamsForHeader hdr) expectedInnerVk expectedClaim
          (hop3VkDigest64With H (hop3TierParams hdr.hop3Tier) expectedInnerVk) innerBody
          (hop4aVkOptForHeaderWith H hdr) <;> simp_all
      simp [hokf] at hrun

/-- Production specialization of `verifyBoundHop4EnvelopeForWhirVerWith_sound` using real compiled
`prodWhirVerConfig` (all 9 `(viaM24Bridge, hop3Tier, preset)` compiled `WhirVerTables` configs). -/
theorem verifyBoundHop4Envelope_sound (expectedInnerVk expectedClaim : Digest64)
    (envelope : ByteArray)
    (h : verifyBoundHop4Envelope expectedInnerVk expectedClaim envelope = true) :
    hop4EnvelopeHeaderBytes ≤ envelope.size ∧
    ∃ (hdr : WhirEnvelopeHeaderV2) (innerBody : ByteArray),
      envelope.size < hop4MaxBytesForMode hdr.mode ∧
      decodeWhirEnvelopeV2 envelope true = some (hdr, innerBody) ∧
      hdr.innerVkDigest64 = expectedInnerVk ∧
      hdr.claimDigest64 = expectedClaim ∧
      (let hop3Vk := hop3VkDigest64 (hop3TierParams hdr.hop3Tier) expectedInnerVk
       let hop4aVk? := hop4aVkOptForHeaderWith blake2bWhirOracle hdr
       (hdr.mode = .transparent →
         verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle (prodWhirVerConfig hdr)
           (hop4ParamsForHeader hdr) expectedInnerVk expectedClaim hop3Vk innerBody hop4aVk? = true) ∧
       (hdr.mode = .zk →
         verifyBoundHop4ZkForWhirVerWith blake2bWhirOracle (prodWhirVerConfig hdr)
           (hop4ParamsForHeader hdr) expectedInnerVk expectedClaim hop3Vk innerBody hop4aVk? = true)) :=
  verifyBoundHop4EnvelopeForWhirVerWith_sound blake2bWhirOracle prodWhirVerConfig
    expectedInnerVk expectedClaim envelope h

/-- Both Path I `Hop 4a` `m = 24` transparent bridge parameter sets (`v7-J` `[65,49,41,35,32]` &
`CDHZ25` `[66,50,42,36,33]`, `#1276`) are structurally valid `20`-column transparent WHIR presets. -/
theorem hop4M24TransParams_valid :
    ∀ pr : Hop4Preset,
      (hop4M24TransParams pr).shapeValid = true ∧
      (hop4M24TransParams pr).mode = .transparent ∧
      (hop4M24TransParams pr).numCols = 20 ∧
      (hop4M24TransParams pr).logNumRows = 24 ∧
      (hop4M24TransParams pr).queryPowBits = 32 := by
  intro pr; cases pr <;> decide

/-- Exact slot-count certificate for `m = 22`: `12` `4`-ary GKR layers + deg-5 AIR + deg-2 shift = `982` slots. -/
theorem hop4ZkMaskLayout_22_totalSlots :
    (Hop4ZkMaskLayout.build 22).totalSlots = 982 := by
  decide

/-- Exact slot-count certificate for locked Option A `m_4 = 23` (`L_gkr = 25`, `1` top binary + `12` `4`-ary
GKR layers + deg-5 outer AIR + deg-2 shift-batching = `1057` MSB slots `< 32768 = 2^(R*k)`!). -/
theorem hop4ZkMaskLayout_23_totalSlots :
    (Hop4ZkMaskLayout.build 23).totalSlots = 1057 := by
  decide

/-- Both locked Option A (`m_4 = 23`) `Hop 4` ZK parameter sets (`v7-J` `qpow=32`, `CDHZ25` `qpow=34`)
pass `validateHop4ZkLayout` (blinding budget + `2^(numRounds * k) = 32768 > 1057` residual mixing). -/
theorem hop4ProdParams_zk_layouts_valid :
    (validateHop4ZkLayout (hop4ProdParams .v7J .zk)).isSome = true ∧
    (validateHop4ZkLayout (hop4ProdParams .cdhz25 .zk)).isSome = true := by
  decide

/-! ### 1b. Kernel-Verified Option A (`m_4 = 23`) `(7/8)/2^259` `WhirMCA.FullQrom259OK` Certificates (`#1295`/`#1298`) -/

section OptionAM23QromCerts

open Cryptix.CertiWHIR.WhirMCA

def hop4V7JM23ZkLadder : WhirMCA.WhirLadderCert :=
  { initLogMsg := 24, initLogBlowup := 8, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 9, oodSamples := 2, qpow := 32,
    rounds := [
      ⟨⟨24,  8, 109800, 68719474687⟩, 65, 32⟩,
      ⟨⟨21, 10,  37547, 34359730175⟩, 49, 32⟩,
      ⟨⟨18, 12,  24531, 17179836415⟩, 41, 32⟩,
      ⟨⟨15, 14,  13856,  8589803518⟩, 35, 32⟩,
      ⟨⟨12, 16,  14196,  4294442975⟩, 32, 32⟩
    ] }

def hop4Cdhz25M23ZkLadder : WhirMCA.WhirLadderCert :=
  { initLogMsg := 24, initLogBlowup := 8, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 9, oodSamples := 2, qpow := 34,
    rounds := [
      ⟨⟨24,  8, 117818, 68719474687⟩, 65, 34⟩,
      ⟨⟨21, 10,  42386, 34359730175⟩, 49, 34⟩,
      ⟨⟨18, 12,  27628, 17179836415⟩, 41, 34⟩,
      ⟨⟨15, 14,  22137,  8589803518⟩, 36, 34⟩,
      ⟨⟨12, 16,  15550,  4294442975⟩, 32, 34⟩
    ] }

def hop4V7JM23TransLadder : WhirMCA.WhirLadderCert :=
  { initLogMsg := 23, initLogBlowup := 9, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 8, oodSamples := 2, qpow := 28,
    rounds := [
      ⟨⟨23,  9, 78367, 48592005103⟩, 58, 28⟩,
      ⟨⟨20, 11, 27039, 24295992414⟩, 46, 28⟩,
      ⟨⟨17, 13, 19533, 12147955658⟩, 39, 28⟩,
      ⟨⟨14, 15,  9609,  6073815633⟩, 34, 28⟩,
      ⟨⟨11, 17,  8537,  3036258954⟩, 31, 28⟩
    ] }

def hop4Cdhz25M23TransLadder : WhirMCA.WhirLadderCert :=
  { initLogMsg := 23, initLogBlowup := 9, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 8, oodSamples := 2, qpow := 28,
    rounds := [
      ⟨⟨23,  9, 104850, 48592005103⟩, 60, 28⟩,
      ⟨⟨20, 11,  45950, 24295992414⟩, 47, 28⟩,
      ⟨⟨17, 13,  30000, 12147955658⟩, 40, 28⟩,
      ⟨⟨14, 15,  19900,  6073815633⟩, 35, 28⟩,
      ⟨⟨11, 17,  16150,  3036258954⟩, 32, 28⟩
    ] }

theorem hop4V7JM23ZkLadder_fullQrom259_ok : hop4V7JM23ZkLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop4V7JM23ZkLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop4Cdhz25M23ZkLadder_fullQrom259_ok : hop4Cdhz25M23ZkLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop4Cdhz25M23ZkLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop4V7JM23TransLadder_fullQrom259_ok : hop4V7JM23TransLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop4V7JM23TransLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop4Cdhz25M23TransLadder_fullQrom259_ok : hop4Cdhz25M23TransLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop4Cdhz25M23TransLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end OptionAM23QromCerts

/-! ## 2. Explicitly Quantified Sumcheck, `4`-Ary GKR, & Schwartz-Zippel Bounds (`Fp5Model`) -/

/-- Exact `RbrSound` bound for any `Hop 4` GKR sumcheck layer (`deg = 3` binary or `deg = 5` `4`-ary):
each round fails with probability `≤ deg / p^5` over `Fp5Model`. -/
theorem hop4_gkr_layer_rbr_sound {deg l : Nat}
    {trueSum : List Fp5Model → Fp5Model} {honest : List Fp5Model → Fp5Model[X]}
    (spec : SumcheckSpec deg trueSum honest) (σ₀ : Fp5Model) :
    RbrSound l (sumcheckDoomed deg σ₀ trueSum)
      (fun _ => (deg : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  have h := air_sumcheck_rbr_sound (F := Fp5Model) (d := deg) (m := l) spec σ₀
  simpa [Fp5Model.card_fp5Model] using h

/-- Exact `RbrSound` bound for the `(m - 2)`-round degree-5 outer `4`-row banked AIR sumcheck
(`≤ 5 / p^5` per round over `Fp5Model`). -/
theorem hop4_outer_air_rbr_sound {mHi : Nat}
    {trueSum : List Fp5Model → Fp5Model} {honest : List Fp5Model → Fp5Model[X]}
    (spec : SumcheckSpec 5 trueSum honest) (σ₀ : Fp5Model) :
    RbrSound mHi (sumcheckDoomed 5 σ₀ trueSum)
      (fun _ => (5 : ℝ) / (Goldilocks.order : ℝ) ^ 5) :=
  hop4_gkr_layer_rbr_sound spec σ₀

/-- Exact `RbrSound` bound for the `m`-round degree-2 shift-batching sumcheck
(`≤ 2 / p^5` per round over `Fp5Model`). -/
theorem hop4_shift_batch_rbr_sound {m : Nat}
    {trueSum : List Fp5Model → Fp5Model} {honest : List Fp5Model → Fp5Model[X]}
    (spec : SumcheckSpec 2 trueSum honest) (σ₀ : Fp5Model) :
    RbrSound m (sumcheckDoomed 2 σ₀ trueSum)
      (fun _ => (2 : ℝ) / (Goldilocks.order : ℝ) ^ 5) :=
  hop4_gkr_layer_rbr_sound spec σ₀

/-- **Schwartz-Zippel Soundness of `zeta`-Folded AIR Constraint Batching (`foldResiduals`):**
Evaluating `foldResiduals zeta res` equals `(resPoly res).eval zeta`; if ANY residual in `res`
is non-zero, then `foldResiduals zeta res = 0` holds for a fraction `≤ res.length / p^5` of
challenges `zeta ∈ Fp5Model`! -/
noncomputable def residualsPoly : List Fp5Model → Fp5Model[X]
  | [] => 0
  | r :: rs => C r + X * residualsPoly rs

theorem natDegree_residualsPoly_le (rs : List Fp5Model) :
    (residualsPoly rs).natDegree ≤ rs.length := by
  induction rs with
  | nil => simp [residualsPoly]
  | cons r rs ih =>
    unfold residualsPoly
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · refine (natDegree_mul_le (p := X) (q := residualsPoly rs)).trans ?_
      have hx : (X : Fp5Model[X]).natDegree ≤ 1 := natDegree_X_le
      simp only [List.length_cons]
      omega

theorem residualsPoly_ne_zero_of_exists {rs : List Fp5Model} (h : ∃ r ∈ rs, r ≠ 0) :
    residualsPoly rs ≠ 0 := by
  induction rs with
  | nil => rcases h with ⟨_, hmem, _⟩; simp at hmem
  | cons r rs ih =>
    intro h0
    have hcoeff0 := congrArg (fun p => p.eval 0) h0
    simp only [residualsPoly, eval_add, eval_C, eval_mul, eval_X, zero_mul, add_zero,
      eval_zero] at hcoeff0
    rcases h with ⟨x, hx, hne⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact hne hcoeff0
    · have hX : X * residualsPoly rs = 0 := by
        simpa [residualsPoly, hcoeff0] using h0
      exact ih ⟨x, hmem, hne⟩ (mul_left_cancel₀ X_ne_zero (by simpa using hX))

private theorem ring_fold_step {R : Type} [CommRing R] (acc zPow r ζ e : R) :
    acc + zPow * r + zPow * ζ * e = acc + zPow * (r + ζ * e) := by ring

theorem foldResiduals_toModel_eq_eval (zeta : GoldilocksExt5) (rs : List GoldilocksExt5) :
    GoldilocksExt5.toModel (foldResiduals zeta rs) =
      (residualsPoly (rs.map GoldilocksExt5.toModel)).eval (GoldilocksExt5.toModel zeta) := by
  have hgo : ∀ (xs : List GoldilocksExt5) (acc zPow : GoldilocksExt5),
      GoldilocksExt5.toModel (foldResidualsGo zeta xs acc zPow) =
        GoldilocksExt5.toModel acc +
          GoldilocksExt5.toModel zPow *
            (residualsPoly (xs.map GoldilocksExt5.toModel)).eval (GoldilocksExt5.toModel zeta) := by
    intro xs
    induction xs with
    | nil =>
      intro acc zPow
      rw [foldResidualsGo, List.map_nil, residualsPoly, eval_zero, mul_zero, add_zero]
    | cons r rest ih =>
      intro acc zPow
      rw [foldResidualsGo, ih, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul,
        GoldilocksExt5.toModel_mul, List.map_cons, residualsPoly, eval_add, eval_C, eval_mul, eval_X]
      exact ring_fold_step _ _ _ _ _
  rw [foldResiduals, hgo, GoldilocksExt5.toModel_zero, GoldilocksExt5.toModel_one, zero_add, one_mul]

/-- Explicit `FractionLE` Schwartz-Zippel bound for `foldResiduals`: if any residual in `rs` is
non-zero, `foldResiduals zeta rs = 0` on at most `rs.length / p^5` of `zeta ∈ Fp5Model`. -/
theorem foldResiduals_schwartz_zippel {rs : List Fp5Model} (h : ∃ r ∈ rs, r ≠ 0) :
    FractionLE (fun ζ : Fp5Model => (residualsPoly rs).eval ζ = 0)
      ((rs.length : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  have hne := residualsPoly_ne_zero_of_exists h
  have hfb := fractionLE_eval_eq_zero hne
  refine hfb.mono_right ?_
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model]; push_cast; rfl
  rw [hcard]
  have hdeg : ((residualsPoly rs).natDegree : ℝ) ≤ (rs.length : ℝ) := by
    exact_mod_cast natDegree_residualsPoly_le rs
  have hpos : (0 : ℝ) ≤ (Goldilocks.order : ℝ) ^ 5 := by positivity
  gcongr

/-- **`4`-Ary GKR Public-Boundary Soundness (`v_num_0 = pub_rat * v_den_0`):**
In any `4`-ary GKR rational-addition tree `T` whose root satisfies `num_0 = pubRat * den_0`
with `den_0 ≠ 0`, every leaf denominator is non-zero AND the sum of leaf fractions minus
`pubRat` equals EXACTLY `0` (ready to invoke `gkr_logup_schwartz_zippel_sound`!). -/
theorem hop4_gkr_pub_rat_sound {L : Nat} (T : Gkr4AryTree Fp5Model L) (pubRat : Fp5Model)
    (hden : T.den ⟨0, Nat.zero_lt_succ L⟩ ⟨0, by simp⟩ ≠ 0)
    (hroot : T.num ⟨0, Nat.zero_lt_succ L⟩ ⟨0, by simp⟩ =
      pubRat * T.den ⟨0, Nat.zero_lt_succ L⟩ ⟨0, by simp⟩) :
    (∀ j : Fin (4 ^ L), T.den (Fin.last L) j ≠ 0) ∧
    (∑ j : Fin (4 ^ L), T.num (Fin.last L) j / T.den (Fin.last L) j) - pubRat = 0 := by
  obtain ⟨hleaves, hsum⟩ := gkr4_tree_rational_sum T hden
  refine ⟨hleaves, ?_⟩
  rw [← hsum, hroot, mul_div_cancel_right₀ pubRat hden, sub_self]

/-- **Exact Public-Statement Recovery from `TAG_PUB_IO` LogUp Bus Balance:**
Suppose a `TAG_PUB_IO` bus multiset consists of `+1` trace emissions for witnessed digests
`(wInnerVk, wClaim, wHop3Vk)` and `-1` verifier boundary entries for public digests
`(innerVk, claim, hop3Vk)` (each encoded as 4 `u32`-limb tuples under `tagPubIo = 9`).
Whenever `Model.Balanced` holds on this bus, the witnessed digests equal the EXACT public digests:
`wInnerVk = innerVk ∧ wClaim = claim ∧ wHop3Vk = hop3Vk`! -/
theorem hop4_pub_io_balance_implies_exact_digests
    (wInnerVk wClaim wHop3Vk innerVk claim hop3Vk : Digest64)
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced
      (((hop4PubIoTuples wInnerVk wClaim wHop3Vk).toList.map fun t =>
          ((1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) ++
       ((hop4PubIoTuples innerVk claim hop3Vk).toList.map fun t =>
          ((-1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)))) :
    wInnerVk = innerVk ∧ wClaim = claim ∧ wHop3Vk = hop3Vk := by
  let enc (d : Digest64) (base : Nat) : List (List Fp5Model) :=
    (digest64PubIoTuples base d).toList.map fun t =>
      (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel
  let wAll : List (List Fp5Model) :=
    enc wInnerVk 0 ++ enc wClaim 4 ++ enc wHop3Vk 8
  let pAll : List (List Fp5Model) :=
    enc innerVk 0 ++ enc claim 4 ++ enc hop3Vk 8
  have hwAll_eq : ((hop4PubIoTuples wInnerVk wClaim wHop3Vk).toList.map fun t =>
      ((1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) =
      wAll.map (fun u => (1, u)) := by
    simp [wAll, enc, hop4PubIoTuples, List.map_append, List.map_map, Function.comp_def]
  have hpAll_eq : ((hop4PubIoTuples innerVk claim hop3Vk).toList.map fun t =>
      ((-1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) =
      pAll.map (fun u => (-1, u)) := by
    simp [pAll, enc, hop4PubIoTuples, List.map_append, List.map_map, Function.comp_def]
  rw [hwAll_eq, hpAll_eq] at hbal
  -- Helper: any element `u ∈ wAll` must also appear in `pAll` (otherwise its positive count `∈ [1, 12]`
  -- cannot sum to `0` in `Fp5Model`!)
  have hmem_p : ∀ u ∈ wAll, u ∈ pAll := by
    intro u hu
    by_contra hnot
    have hnot_fp : ∀ v ∈ pAll, fpPoly v ≠ fpPoly u := by
      intro v hv heq
      have hlen_w : ∀ x ∈ wAll, x.length = 6 := by
        intro x hx
        simp only [wAll, enc, List.mem_append, List.mem_map] at hx
        rcases hx with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
          · simp only [Array.mem_toList_iff, digest64PubIoTuples, Array.mem_ofFn] at ht
            rcases ht with ⟨k, rfl⟩
            rfl
      have hlen_p : ∀ x ∈ pAll, x.length = 6 := by
        intro x hx
        simp only [pAll, enc, List.mem_append, List.mem_map] at hx
        rcases hx with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
          · simp only [Array.mem_toList_iff, digest64PubIoTuples, Array.mem_ofFn] at ht
            rcases ht with ⟨k, rfl⟩
            rfl
      have hvu : v = u := (fpPoly_eq_iff_of_length_eq ((hlen_p v hv).trans (hlen_w u hu).symm)).mp heq
      exact hnot (hvu ▸ hv)
    have hsupp : ∀ it ∈ (wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))),
        fpPoly it.2 = fpPoly u → it.1 = 1 ∨ u ∈ ({x | x ∈ pAll} : Set (List Fp5Model)) := by
      intro it hit hfp
      rcases List.mem_append.mp hit with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨x, _, rfl⟩
        exact Or.inl rfl
      · rcases List.mem_map.mp h2 with ⟨v, hv, rfl⟩
        exact absurd hfp (hnot_fp v hv)
    have hpos : 0 < ((wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))).filter
        fun it => decide (fpPoly it.2 = fpPoly u)).length := by
      rw [List.length_pos_iff_exists_mem]
      refine ⟨(1, u), List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩),
        by simp⟩⟩
    have hlen_all : (wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))).length = 24 := by
      simp [wAll, pAll, enc, digest64PubIoTuples]
    have hlt : ((wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))).filter
        fun it => decide (fpPoly it.2 = fpPoly u)).length < Goldilocks.order := by
      have h1 := List.length_filter_le (fun it : Fp5Model × List Fp5Model =>
        decide (fpPoly it.2 = fpPoly u))
        (wAll.map (fun x => ((1 : Fp5Model), x)) ++ pAll.map (fun x => ((-1 : Fp5Model), x)))
      have hp : 24 < Goldilocks.order := by unfold Goldilocks.order; omega
      omega
    exact hnot (balanced_mem_of_positive_query hbal hsupp hpos hlt)
  -- Since the 12 `io_idx` values `0..11` are pairwise distinct in `Fp5Model`, each slot `i ∈ 0..11`
  -- in `wAll` must match the EXACT corresponding slot `i` in `pAll`!
  have hio_inj : ∀ a b : Nat, a < 12 → b < 12 →
      GoldilocksExt5.toModel (ext5OfNat a) = GoldilocksExt5.toModel (ext5OfNat b) → a = b := by
    intro a b ha hb hab
    rw [toModel_ext5OfNat, toModel_ext5OfNat] at hab
    have hc0 : (a : GoldilocksField) = (b : GoldilocksField) := by
      have h1 : (a : Fp5Model) = Fp5Model.embed (a : GoldilocksField) :=
        (map_natCast Fp5Model.embedHom a).symm
      have h2 : (b : Fp5Model) = Fp5Model.embed (b : GoldilocksField) :=
        (map_natCast Fp5Model.embedHom b).symm
      rw [h1, h2] at hab
      exact congrArg Fp5Model.c0 hab
    have hp : 12 < Goldilocks.order := by unfold Goldilocks.order; omega
    have hv := congrArg ZMod.val hc0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have hmatch_block : ∀ (base : Nat) (wd pd : Digest64), base + 4 ≤ 12 →
      (∀ k : Fin 4,
        ((tagPubIo : Fp5Model) ::
          ((digest64PubIoTuples base wd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∈ pAll) →
      (∀ v ∈ pAll, ∀ k : Fin 4,
        v = ((tagPubIo : Fp5Model) ::
          ((digest64PubIoTuples base wd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) →
        ((digest64PubIoTuples base wd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel =
        ((digest64PubIoTuples base pd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) →
      wd = pd := by
    intro base wd pd _ hmem hall
    apply digest64PubIoTuples_toModel_injective base wd pd
    apply Array.ext
    · simp [digest64PubIoTuples]
    · intro i hi1 _
      have hi : i < 4 := by simpa [digest64PubIoTuples] using hi1
      simp only [Array.getElem_map]
      exact hall _ (hmem ⟨i, hi⟩) ⟨i, hi⟩ rfl
  have hpAll_slot : ∀ v ∈ pAll,
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 0 innerVk)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∨
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 4 claim)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∨
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 8 hop3Vk)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) := by
    intro v hv
    simp only [pAll, enc, List.mem_append, List.mem_map] at hv
    rcases hv with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · left
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      have hi4 : i < 4 := by simpa [digest64PubIoTuples] using hi
      exact ⟨⟨i, hi4⟩, rfl⟩
    · right; left
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      have hi4 : i < 4 := by simpa [digest64PubIoTuples] using hi
      exact ⟨⟨i, hi4⟩, rfl⟩
    · right; right
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      have hi4 : i < 4 := by simpa [digest64PubIoTuples] using hi
      exact ⟨⟨i, hi4⟩, rfl⟩
  have hidx_eq : ∀ {b1 b2 : Nat} {d1 d2 : Digest64} {k1 k2 : Fin 4},
      b1 + k1.val < 12 → b2 + k2.val < 12 →
      ((tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples b1 d1)[k1.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) =
      ((tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples b2 d2)[k2.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) →
      b1 + k1.val = b2 + k2.val := by
    intro b1 b2 d1 d2 k1 k2 h1 h2 heq
    have hhd := congrArg (fun l => l.getD 1 0) heq
    simp only [digest64PubIoTuples, Array.getElem_ofFn, List.map_cons,
      List.getD_cons_succ, List.getD_cons_zero] at hhd
    exact hio_inj _ _ h1 h2 hhd
  refine ⟨?_, ?_, ?_⟩
  · refine hmatch_block 0 wInnerVk innerVk (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 0 wInnerVk)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
  · refine hmatch_block 4 wClaim claim (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 4 wClaim)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm
      · have := hidx_eq (by omega) (by omega) heq; omega
  · refine hmatch_block 8 wHop3Vk hop3Vk (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_right _ ?_
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 8 wHop3Vk)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm

/-- **Exact Public-Statement Recovery for Bridged `Hop 4b` (`viaM24Bridge = true`, `io_idx = 0..15`,
Helium QC P2-4):**
Whenever `Model.Balanced` holds on the `16`-tuple `TAG_PUB_IO` bus (`+1` witnessed digests
`(wInnerVk, wClaim, wHop3Vk, wHop4aVk)` vs `-1` verifier boundary digests
`(innerVk, claim, hop3Vk, hop4aVk)` across `io_idx = 0..15`), ALL FOUR 64-byte digests match
identically! -/
theorem hop4_bridged_pub_io_balance_implies_exact_digests
    (wInnerVk wClaim wHop3Vk wHop4aVk innerVk claim hop3Vk hop4aVk : Digest64)
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced
      ((((hop4PubIoTuples wInnerVk wClaim wHop3Vk ++ digest64PubIoTuples 12 wHop4aVk).toList.map fun t =>
          ((1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) ++
       ((hop4PubIoTuples innerVk claim hop3Vk ++ digest64PubIoTuples 12 hop4aVk).toList.map fun t =>
          ((-1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel))))) :
    wInnerVk = innerVk ∧ wClaim = claim ∧ wHop3Vk = hop3Vk ∧ wHop4aVk = hop4aVk := by
  let enc (d : Digest64) (base : Nat) : List (List Fp5Model) :=
    (digest64PubIoTuples base d).toList.map fun t =>
      (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel
  let wAll : List (List Fp5Model) :=
    enc wInnerVk 0 ++ enc wClaim 4 ++ enc wHop3Vk 8 ++ enc wHop4aVk 12
  let pAll : List (List Fp5Model) :=
    enc innerVk 0 ++ enc claim 4 ++ enc hop3Vk 8 ++ enc hop4aVk 12
  have hwAll_eq : ((hop4PubIoTuples wInnerVk wClaim wHop3Vk ++ digest64PubIoTuples 12 wHop4aVk).toList.map fun t =>
      ((1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) =
      wAll.map (fun u => (1, u)) := by
    simp [wAll, enc, hop4PubIoTuples, List.map_append, List.map_map, Function.comp_def]
  have hpAll_eq : ((hop4PubIoTuples innerVk claim hop3Vk ++ digest64PubIoTuples 12 hop4aVk).toList.map fun t =>
      ((-1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) =
      pAll.map (fun u => (-1, u)) := by
    simp [pAll, enc, hop4PubIoTuples, List.map_append, List.map_map, Function.comp_def]
  rw [hwAll_eq, hpAll_eq] at hbal
  have hmem_p : ∀ u ∈ wAll, u ∈ pAll := by
    intro u hu
    by_contra hnot
    have hnot_fp : ∀ v ∈ pAll, fpPoly v ≠ fpPoly u := by
      intro v hv heq
      have hlen_w : ∀ x ∈ wAll, x.length = 6 := by
        intro x hx
        simp only [wAll, enc, List.mem_append, List.mem_map] at hx
        rcases hx with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
          · simp only [Array.mem_toList_iff, digest64PubIoTuples, Array.mem_ofFn] at ht
            rcases ht with ⟨k, rfl⟩; rfl
      have hlen_p : ∀ x ∈ pAll, x.length = 6 := by
        intro x hx
        simp only [pAll, enc, List.mem_append, List.mem_map] at hx
        rcases hx with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
          · simp only [Array.mem_toList_iff, digest64PubIoTuples, Array.mem_ofFn] at ht
            rcases ht with ⟨k, rfl⟩; rfl
      have hvu : v = u := (fpPoly_eq_iff_of_length_eq ((hlen_p v hv).trans (hlen_w u hu).symm)).mp heq
      exact hnot (hvu ▸ hv)
    have hsupp : ∀ it ∈ (wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))),
        fpPoly it.2 = fpPoly u → it.1 = 1 ∨ u ∈ ({x | x ∈ pAll} : Set (List Fp5Model)) := by
      intro it hit hfp
      rcases List.mem_append.mp hit with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨x, _, rfl⟩; exact Or.inl rfl
      · rcases List.mem_map.mp h2 with ⟨v, hv, rfl⟩; exact absurd hfp (hnot_fp v hv)
    have hpos : 0 < ((wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))).filter
        fun it => decide (fpPoly it.2 = fpPoly u)).length := by
      rw [List.length_pos_iff_exists_mem]
      refine ⟨(1, u), List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩),
        by simp⟩⟩
    have hlen_all : (wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))).length = 32 := by
      simp [wAll, pAll, enc, digest64PubIoTuples]
    have hlt : ((wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))).filter
        fun it => decide (fpPoly it.2 = fpPoly u)).length < Goldilocks.order := by
      have h1 := List.length_filter_le (fun it : Fp5Model × List Fp5Model =>
        decide (fpPoly it.2 = fpPoly u))
        (wAll.map (fun x => ((1 : Fp5Model), x)) ++ pAll.map (fun x => ((-1 : Fp5Model), x)))
      have hp : 32 < Goldilocks.order := by unfold Goldilocks.order; omega
      omega
    exact hnot (balanced_mem_of_positive_query hbal hsupp hpos hlt)
  have hio_inj : ∀ a b : Nat, a < 16 → b < 16 →
      GoldilocksExt5.toModel (ext5OfNat a) = GoldilocksExt5.toModel (ext5OfNat b) → a = b := by
    intro a b ha hb hab
    rw [toModel_ext5OfNat, toModel_ext5OfNat] at hab
    have hc0 : (a : GoldilocksField) = (b : GoldilocksField) := by
      have h1 : (a : Fp5Model) = Fp5Model.embed (a : GoldilocksField) :=
        (map_natCast Fp5Model.embedHom a).symm
      have h2 : (b : Fp5Model) = Fp5Model.embed (b : GoldilocksField) :=
        (map_natCast Fp5Model.embedHom b).symm
      rw [h1, h2] at hab
      exact congrArg Fp5Model.c0 hab
    have hp : 16 < Goldilocks.order := by unfold Goldilocks.order; omega
    have hv := congrArg ZMod.val hc0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have hmatch_block : ∀ (base : Nat) (wd pd : Digest64), base + 4 ≤ 16 →
      (∀ k : Fin 4,
        ((tagPubIo : Fp5Model) ::
          ((digest64PubIoTuples base wd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∈ pAll) →
      (∀ v ∈ pAll, ∀ k : Fin 4,
        v = ((tagPubIo : Fp5Model) ::
          ((digest64PubIoTuples base wd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) →
        ((digest64PubIoTuples base wd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel =
        ((digest64PubIoTuples base pd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) →
      wd = pd := by
    intro base wd pd _ hmem hall
    apply digest64PubIoTuples_toModel_injective base wd pd
    apply Array.ext
    · simp [digest64PubIoTuples]
    · intro i hi1 _
      have hi : i < 4 := by simpa [digest64PubIoTuples] using hi1
      simp only [Array.getElem_map]
      exact hall _ (hmem ⟨i, hi⟩) ⟨i, hi⟩ rfl
  have hpAll_slot : ∀ v ∈ pAll,
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 0 innerVk)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∨
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 4 claim)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∨
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 8 hop3Vk)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∨
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 12 hop4aVk)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) := by
    intro v hv
    simp only [pAll, enc, List.mem_append, List.mem_map] at hv
    rcases hv with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · left
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      exact ⟨⟨i, by simpa [digest64PubIoTuples] using hi⟩, rfl⟩
    · right; left
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      exact ⟨⟨i, by simpa [digest64PubIoTuples] using hi⟩, rfl⟩
    · right; right; left
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      exact ⟨⟨i, by simpa [digest64PubIoTuples] using hi⟩, rfl⟩
    · right; right; right
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      exact ⟨⟨i, by simpa [digest64PubIoTuples] using hi⟩, rfl⟩
  have hidx_eq : ∀ {b1 b2 : Nat} {d1 d2 : Digest64} {k1 k2 : Fin 4},
      b1 + k1.val < 16 → b2 + k2.val < 16 →
      ((tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples b1 d1)[k1.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) =
      ((tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples b2 d2)[k2.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) →
      b1 + k1.val = b2 + k2.val := by
    intro b1 b2 d1 d2 k1 k2 h1 h2 heq
    have hhd := congrArg (fun l => l.getD 1 0) heq
    simp only [digest64PubIoTuples, Array.getElem_ofFn, List.map_cons,
      List.getD_cons_succ, List.getD_cons_zero] at hhd
    exact hio_inj _ _ h1 h2 hhd
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hmatch_block 0 wInnerVk innerVk (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 0 wInnerVk)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
  · refine hmatch_block 4 wClaim claim (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 4 wClaim)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
  · refine hmatch_block 8 wHop3Vk hop3Vk (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 8 wHop3Vk)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm
      · have := hidx_eq (by omega) (by omega) heq; omega
  · refine hmatch_block 12 wHop4aVk hop4aVk (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_right _ ?_
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 12 wHop4aVk)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm

/-! ## 3. Zero-Tautology `CoreChipAir` v2 Micro-VM Soundness (`microVm_air_sound`) -/

/-! ### 3.1 Elementary Field, Canonicalization, & General Acyclic DAG Flow Lemmas -/

/-- `Goldilocks.toNat` equals `(Goldilocks.toZMod a).val` (both `< Goldilocks.order`). -/
theorem gl_toNat_eq_toZMod_val (a : Goldilocks) : a.toNat = (Goldilocks.toZMod a).val := by
  have hlt : a.toNat < Goldilocks.order := Goldilocks.toNat_lt_order a
  have hmod := toZMod_ofNat a.toNat
  have heq : Goldilocks.ofNat a.toNat = a := by
    apply Goldilocks.ext
    unfold Goldilocks.ofNat Goldilocks.ofUInt64
    have hmod_eq : a.toNat % Goldilocks.order = a.toNat := Nat.mod_eq_of_lt hlt
    rw [hmod_eq]
    have hu : a.toNat.toUInt64 = a.val := by
      apply UInt64.toNat_inj.mp
      have h64 : Goldilocks.order < 2 ^ 64 := by unfold Goldilocks.order; omega
      show a.toNat % 2 ^ 64 = a.val.toNat
      exact Nat.mod_eq_of_lt (lt_trans hlt h64)
    rw [hu]; simp only [a.canonical, ↓reduceDIte]
  rw [heq] at hmod
  rw [hmod, ZMod.val_natCast_of_lt hlt]

theorem gl_toNat_ofNat_of_lt {n : Nat} (hn : n < Goldilocks.order) :
    (Goldilocks.ofNat n).toNat = n := by
  rw [gl_toNat_eq_toZMod_val, toZMod_ofNat, ZMod.val_natCast_of_lt hn]

theorem gl_ofNat_toNat (a : Goldilocks) : Goldilocks.ofNat a.toNat = a :=
  toZMod_injective (by rw [toZMod_ofNat, gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val])

private theorem gl_mul_one_one : (1 : Goldilocks) * 1 = 1 :=
  toZMod_injective (by simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_one])

theorem gl_ofNat_inj_of_lt {a b : Nat} (ha : a < Goldilocks.order) (hb : b < Goldilocks.order)
    (h : Goldilocks.ofNat a = Goldilocks.ofNat b) : a = b := by
  have := congrArg Goldilocks.toNat h
  rwa [gl_toNat_ofNat_of_lt ha, gl_toNat_ofNat_of_lt hb] at this

theorem gl_toZMod_sub_eq_zero {a b : Goldilocks} (h : a - b = Goldilocks.zero) : a = b := by
  have hz := congrArg Goldilocks.toZMod h
  rw [Goldilocks.toZMod_sub, gl_toZMod_zero] at hz
  exact toZMod_injective (sub_eq_zero.mp hz)

theorem gl_mul_sub_one_eq_zero {a : Goldilocks} (h : a * (a - 1) = Goldilocks.zero) :
    a = 0 ∨ a = 1 := by
  have hz := congrArg Goldilocks.toZMod h
  rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, gl_toZMod_zero] at hz
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact Or.inl ((toZMod_eq_zero_iff _).mp h0)
  · exact Or.inr ((toZMod_eq_one_iff _).mp (sub_eq_zero.mp h1))

theorem gl_mul_eq_zero_of_one {a b : Goldilocks} (ha : a = 1) (h : a * b = Goldilocks.zero) :
    b = Goldilocks.zero := by
  have hz := congrArg Goldilocks.toZMod h
  rw [Goldilocks.toZMod_mul, gl_toZMod_zero, ha, Goldilocks.toZMod_one, one_mul] at hz
  exact (toZMod_eq_zero_iff _).mp hz

theorem gl_one_ne_zero : (1 : Goldilocks) ≠ Goldilocks.zero := by
  intro h
  have hz := congrArg Goldilocks.toZMod h
  rw [Goldilocks.toZMod_one, gl_toZMod_zero] at hz
  exact one_ne_zero hz

theorem gl_inv2_mul_two : Goldilocks.ofNat 2 * inv2Base = (1 : Goldilocks) := by
  decide

theorem gl_inv256_mul_256 : Goldilocks.ofNat 256 * inv256Base = (1 : Goldilocks) := by
  decide

/-- Canonical `< Goldilocks.order` check used identically in `s_Rom` and `d_pack`:
given `lo < 2^32`, `hi < 2^32`, `(0xFFFFFFFF - hi) * invD = chk`, and `lo * (1 - chk) = 0`,
we MUST have `lo + 2^32 * hi < Goldilocks.order` (zero wraparound modulo `p`)! -/
theorem gl_canon_u64_lt_order (lo hi : Nat) (invD chk : Goldilocks)
    (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32)
    (hchk : (fieldOfNat 0xFFFFFFFF - Goldilocks.ofNat hi) * invD - chk = Goldilocks.zero)
    (hlo0 : Goldilocks.ofNat lo * ((1 : Goldilocks) - chk) = Goldilocks.zero) :
    lo + 2 ^ 32 * hi < Goldilocks.order := by
  have hmax : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
  by_cases hlt : hi < 2 ^ 32 - 1
  · unfold Goldilocks.order; omega
  · have hhiEq : hi = 2 ^ 32 - 1 := by omega
    have hchk0 : chk = Goldilocks.zero := by
      have h1 := gl_toZMod_sub_eq_zero hchk
      have hdiff : Goldilocks.toZMod (fieldOfNat 0xFFFFFFFF - Goldilocks.ofNat hi) = 0 := by
        rw [Goldilocks.toZMod_sub, toZMod_fieldOfNat, toZMod_ofNat, hmax, hhiEq, sub_self]
      have hz := congrArg Goldilocks.toZMod h1
      rw [Goldilocks.toZMod_mul, hdiff, zero_mul] at hz
      exact (toZMod_eq_zero_iff _).mp hz.symm
    have hloz : Goldilocks.ofNat lo = Goldilocks.zero := by
      have hz := congrArg Goldilocks.toZMod hlo0
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, hchk0,
        gl_toZMod_zero, sub_zero, mul_one] at hz
      exact (toZMod_eq_zero_iff _).mp hz
    have hloZero : lo = 0 := by
      have hp : 2 ^ 32 < Goldilocks.order := by unfold Goldilocks.order; omega
      exact gl_ofNat_inj_of_lt (by omega) (by unfold Goldilocks.order; omega)
        (by simpa [Goldilocks.zero, Goldilocks.ofNat] using hloz)
    unfold Goldilocks.order; omega

/-- Helper: in `ByteXorLut`, `q < 256` with `Nat.xor q 128 = q + 128` forces `q < 128`
(used by `d_pack` `mode = 3` `SPLIT_BIT`!). -/
theorem xor_128_eq_add_implies_lt_128 {q : Nat} (hq : q < 256) (h : Nat.xor q 128 = q + 128) :
    q < 128 := by
  have hlt : Nat.xor q 128 < 2 ^ 8 := Nat.xor_lt_two_pow (n := 8) (by omega) (by decide)
  omega

/-- Signed net out-flow of a finite multiset of directed edges at vertex `x`:
`#(edges leaving x) - #(edges entering x)` in `ℤ`. -/
def edgeNetFlow {α : Type*} [DecidableEq α] (edges : List (α × α)) (x : α) : Int :=
  ((edges.filter fun e => decide (e.1 = x)).length : Int) -
  ((edges.filter fun e => decide (e.2 = x)).length : Int)

theorem edgeNetFlow_erase {α : Type*} [DecidableEq α] {edges : List (α × α)} {a b : α}
    (hmem : (a, b) ∈ edges) (x : α) :
    edgeNetFlow (edges.erase (a, b)) x =
      edgeNetFlow edges x - (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
  induction edges with
  | nil => simp at hmem
  | cons hd tl ih =>
    by_cases heq : hd = (a, b)
    · subst heq
      simp only [List.erase_cons_head, edgeNetFlow, List.filter_cons]
      by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb] <;> omega
    · have hne : (hd == (a, b)) = false := beq_false_of_ne heq
      have hmem' : (a, b) ∈ tl := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl heq
        · exact ht
      simp only [List.erase_cons, hne, edgeNetFlow, List.filter_cons]
      have hrec := ih hmem'
      simp only [edgeNetFlow] at hrec
      by_cases h1 : hd.1 = x <;> by_cases h2 : hd.2 = x <;> simp [h1, h2] <;> omega

/-- **General Acyclic DAG Flow Path-Extraction Theorem:**
Given ANY finite list of directed edges `edges : List (α × α)` and distinct vertices `start ≠ sink`:
if `edgeNetFlow edges start = 1`, `edgeNetFlow edges sink = -1`, `edgeNetFlow edges x = 0` for
all `x ∉ {start, sink}`, and every edge `(u, v) ∈ edges` satisfies `u ≠ sink`, THEN there exists
a concrete finite path `path : List α` (`path.length ≥ 2`) starting at `start`, ending at `sink`,
with every consecutive pair `(path[i], path[i+1]) ∈ edges`! -/
theorem dag_flow_extract_path {α : Type*} [DecidableEq α] :
    ∀ (n : Nat) (edges : List (α × α)) (start sink : α),
      edges.length ≤ n →
      start ≠ sink →
      (∀ e ∈ edges, e.1 ≠ sink) →
      edgeNetFlow edges start = 1 →
      edgeNetFlow edges sink = -1 →
      (∀ x, x ≠ start → x ≠ sink → edgeNetFlow edges x = 0) →
      ∃ path : List α,
        path.head? = some start ∧
        path.getLast? = some sink ∧
        ∀ (i : Nat) (hi : i + 1 < path.length), (path[i], path[i + 1]) ∈ edges := by
  intro n
  induction n with
  | zero =>
    intro edges start sink hlen _ _ hstart _ _
    have hnil : edges = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    simp [edgeNetFlow] at hstart
  | succ n ih =>
    intro edges start sink hlen hne hnosink hstart hsink hmid
    -- Since `edgeNetFlow edges start = 1 > 0`, there MUST exist an outgoing edge `(start, nxt) ∈ edges`!
    have hout_pos : 0 < (edges.filter fun e => decide (e.1 = start)).length := by
      unfold edgeNetFlow at hstart
      omega
    obtain ⟨e, he⟩ := List.length_pos_iff_exists_mem.mp hout_pos
    rcases List.mem_filter.mp he with ⟨he_mem, he_src⟩
    have hsrc : e.1 = start := of_decide_eq_true he_src
    let nxt := e.2
    have hpair : (start, nxt) ∈ edges := by
      have : (start, nxt) = e := by cases e; simp only [nxt] at *; exact Prod.ext hsrc.symm rfl
      rw [this]; exact he_mem
    by_cases hdone : nxt = sink
    · refine ⟨[start, sink], rfl, rfl, ?_⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa [hdone] using hpair
    · -- Remove `(start, nxt)` and recurse on `edges' = edges.erase (start, nxt)`!
      let edges' := edges.erase (start, nxt)
      have hlen' : edges'.length ≤ n := by
        have hlt : edges'.length < edges.length := by
          rw [List.length_erase_of_mem hpair]
          have : 0 < edges.length := List.length_pos_of_mem hpair
          omega
        omega
      have hsub : ∀ x ∈ edges', x ∈ edges := fun x hx => List.mem_of_mem_erase hx
      have hnosink' : ∀ x ∈ edges', x.1 ≠ sink := fun x hx => hnosink x (hsub x hx)
      have hnxt_flow : edgeNetFlow edges' nxt = 1 := by
        rw [edgeNetFlow_erase hpair nxt]
        by_cases hsn : start = nxt
        · subst hsn; simp [hstart]
        · have h0 := hmid nxt (Ne.symm hsn) hdone
          simp [h0, hsn]
      have hsink_flow : edgeNetFlow edges' sink = -1 := by
        rw [edgeNetFlow_erase hpair sink]
        simp [hsink, hne, hdone]
      have hmid' : ∀ x, x ≠ nxt → x ≠ sink → edgeNetFlow edges' x = 0 := by
        intro x hxn hxs
        rw [edgeNetFlow_erase hpair x]
        by_cases hxs0 : start = x
        · subst hxs0
          have hns : nxt ≠ start := fun h => hxn h.symm
          simp [hstart, hns]
        · have h0 := hmid x (Ne.symm hxs0) hxs
          have hnx : nxt ≠ x := fun h => hxn h.symm
          simp [h0, hxs0, hnx]
      obtain ⟨rest, hhead, hlast, hstep⟩ :=
        ih edges' nxt sink hlen' hdone hnosink' hnxt_flow hsink_flow hmid'
      cases rest with
      | nil => simp at hhead
      | cons r0 rs =>
        have hr0 : r0 = nxt := Option.some.inj hhead
        subst hr0
        refine ⟨start :: nxt :: rs, rfl, ?_, ?_⟩
        · simpa using hlast
        · intro i hi
          cases i with
          | zero => exact hpair
          | succ k =>
            have hk : k + 1 < (nxt :: rs).length := by simp at hi ⊢; omega
            exact hsub _ (hstep k hk)

/-- **Unique Contiguous Integer Chain Theorem (`TAG_ROM_CHAIN 0 → L`, `TAG_MEM_INIT 0 → memSize`):**
If every edge in `edges : List (Nat × Nat)` has the form `(k, k + 1)` with `edgeNetFlow edges 0 = 1`,
`edgeNetFlow edges N = -1` (`N > 0`), and `edgeNetFlow edges x = 0` for `x ∉ {0, N}`, then
EVERY `k < N` has `(k, k + 1) ∈ edges`! -/
theorem dag_flow_covers_range {edges : List (Nat × Nat)} {N : Nat}
    (hN : 0 < N)
    (hstep : ∀ e ∈ edges, e.2 = e.1 + 1 ∧ e.1 < N)
    (h0 : edgeNetFlow edges 0 = 1)
    (hEnd : edgeNetFlow edges N = -1)
    (hmid : ∀ x, x ≠ 0 → x ≠ N → edgeNetFlow edges x = 0) :
    ∀ k < N, (k, k + 1) ∈ edges := by
  obtain ⟨path, hhead, hlast, hpath⟩ :=
    dag_flow_extract_path edges.length edges 0 N (le_refl _) (by omega)
      (fun e he => by have := (hstep e he).2; omega) h0 hEnd hmid
  have hval : ∀ (i : Nat) (hi : i < path.length), path[i] = i := by
    intro i
    induction i with
    | zero =>
      intro hi
      cases path with
      | nil => simp at hi
      | cons p0 ps => exact Option.some.inj hhead
    | succ k ih =>
      intro hi
      have hk : k < path.length := by omega
      have hedge := hpath k hi
      have he2 := (hstep _ hedge).1
      dsimp only at he2
      rw [he2, ih hk]
  have hlen : path.length = N + 1 := by
    have hpos : 0 < path.length := by
      cases path with
      | nil => simp at hhead
      | cons _ _ => simp
    have hlast_eq : path[path.length - 1]'(by omega) = N := by
      have h1 : path.getLast? = some (path[path.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?]
        simp [List.getElem?_eq_getElem (by omega : path.length - 1 < path.length)]
      exact Option.some.inj (h1.symm.trans hlast)
    have hidx := hval (path.length - 1) (by omega)
    omega
  intro k hk
  have hlt : k + 1 < path.length := by omega
  have he := hpath k hlt
  rw [hval k (by omega), hval (k + 1) hlt] at he
  exact he

/-- **Offline RAM Chronological Soundness (`TAG_MEM`):**
Given a chronological list of memory accesses `(ts, isWrite, oldV, newV)` at a single address
`addr`, if the `TAG_MEM` flow starts at `(0, initV)`, ends at `(finalTs, finalV)`, every access
satisfies `prevTs < ts` (enforced by `dt = step - prevTs < 2^24`!), and every read has
`newV = oldV`, then EVERY access's `oldV` equals the EXACT value written by the most recent
preceding write (or `initV` if no write preceded it)! -/
def replayMemHistory {V : Type*} (initV : V) : List (Nat × Bool × V) → V
  | [] => initV
  | (_, isWr, v) :: rest => replayMemHistory (if isWr then v else initV) rest

/-- Single-address `TAG_MEM` chronological chain invariant: stepping from `(ts, curV)` through
valid `(prevTs, oldV) → (nextTs, newV)` edges with `(if isWr then newV else oldV) = newV`
and strictly increasing timestamps `ts < nextTs` preserves exact agreement with `replayMemHistory`. -/
theorem mem_chain_step_sound {V : Type*} {curV : V} {ops : List (Nat × Bool × V × V)}
    (hchain : ∀ (i : Nat) (hi : i < ops.length),
      let op := ops[i]
      (op.2.1 = false → op.2.2.2 = op.2.2.1) ∧
      (if i = 0 then op.2.2.1 = curV
       else op.2.2.1 = (ops[i - 1]'(by omega)).2.2.2)) :
    ∀ (i : Nat) (hi : i < ops.length),
      (ops[i]).2.2.1 = replayMemHistory curV
        ((ops.take i).map fun op => (op.1, op.2.1, op.2.2.2)) := by
  have haux : ∀ (l : List (Nat × Bool × V × V)) (v0 : V),
      (∀ (i : Nat) (hi : i < l.length),
        let op := l[i]
        (op.2.1 = false → op.2.2.2 = op.2.2.1) ∧
        (if i = 0 then op.2.2.1 = v0 else op.2.2.1 = (l[i - 1]'(by omega)).2.2.2)) →
      ∀ (i : Nat) (hi : i < l.length),
        (l[i]).2.2.1 = replayMemHistory v0 ((l.take i).map fun op => (op.1, op.2.1, op.2.2.2)) := by
    intro l
    induction l with
    | nil => intro _ _ i hi; simp at hi
    | cons hd tl ih =>
      intro v0 h i hi
      have hhd := h 0 (by simp)
      simp only [List.getElem_cons_zero, ↓reduceIte] at hhd
      cases i with
      | zero => simp [replayMemHistory, hhd.2]
      | succ k =>
        have hk : k < tl.length := by simpa using hi
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, replayMemHistory]
        have hv1 : (if hd.2.1 = true then hd.2.2.2 else v0) = hd.2.2.2 := by
          cases hwr : hd.2.1
          · simp [hhd.1 hwr, hhd.2]
          · simp
        rw [hv1]
        refine ih hd.2.2.2 ?_ k hk
        intro j hj
        have hstep := h (j + 1) (by simpa using hj)
        simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hstep
        refine ⟨hstep.1, ?_⟩
        cases j with
        | zero => simpa using hstep.2
        | succ m => simpa using hstep.2
  exact haux ops curV hchain

/-! ### 3.2 Unconditional `d_pub` Isolation (`#1241`) & `DomH0Lut(32)` Soundness (`#1242`) -/

/-- **Unconditional `d_pub` Statement Isolation (`#1241`, Helium QC P2-4):**
Every `TAG_PUB_IO` index emitted by `d_pub` (`romIoBaseFixed + k` for `k ∈ 0..4`) is strictly
`≥ 0x10000 = 65536`, completely disjoint from ALL statement `TAG_PUB_IO` indices `0..15`
(`innerVk`, `claim`, `hop3Vk`, and bridged `hop4aVk`) — zero cryptographic assumptions on `claim` required! -/
theorem dPub_never_touches_statement_io (k : Fin 5) (stmtIdx : Nat) (hstmt : stmtIdx < 16) :
    GoldilocksExt5.toModel (ext5OfNat (romIoBaseFixed + k.val)) ≠
    GoldilocksExt5.toModel (ext5OfNat stmtIdx) := by
  intro heq
  rw [toModel_ext5OfNat, toModel_ext5OfNat] at heq
  have hc0 : ((romIoBaseFixed + k.val : Nat) : GoldilocksField) = (stmtIdx : GoldilocksField) := by
    have h1 : ((romIoBaseFixed + k.val : Nat) : Fp5Model) =
        Fp5Model.embed ((romIoBaseFixed + k.val : Nat) : GoldilocksField) :=
      (map_natCast Fp5Model.embedHom _).symm
    have h2 : (stmtIdx : Fp5Model) = Fp5Model.embed (stmtIdx : GoldilocksField) :=
      (map_natCast Fp5Model.embedHom _).symm
    rw [h1, h2] at heq
    exact congrArg Fp5Model.c0 heq
  have hp1 : romIoBaseFixed + k.val < Goldilocks.order := by
    have hk := k.isLt; unfold romIoBaseFixed Goldilocks.order; omega
  have hp2 : stmtIdx < Goldilocks.order := by
    unfold Goldilocks.order; omega
  have hv := congrArg ZMod.val hc0
  rw [ZMod.val_natCast_of_lt hp1, ZMod.val_natCast_of_lt hp2] at hv
  unfold romIoBaseFixed at hv
  omega

/-- **`DomH0Lut(32)` Soundness (`#1242`):**
For EVERY Boolean macro-row index `g : Nat` (including `g % 32 ∈ 26..31`!), `domH0LutTuple`
evaluates to a genuine valid `(domD, lo32(H0[6]), hi32(H0[6]), lo32(H0[7]), hi32(H0[7]))`
tuple with `domD < numBlake2bDomains` (`26`) and `H0 = blake2bDomainH0 domD`!
Zero forged `(0, 0, 0, 0, 0)` tuple can EVER be supplied by `s_Lut`! -/
theorem domH0LutTuple_valid_for_all_32 (g : Nat) (xHi : Array Goldilocks)
    (hx : ∀ i < 5, xHi.getD i 0 = if (g >>> i) % 2 == 1 then (1 : Goldilocks) else 0) :
    let domD := if g % 32 < numBlake2bDomains then g % 32 else 0
    let h0 := blake2bDomainH0 domD
    domD < numBlake2bDomains ∧
    domH0LutTuple xHi =
      (fieldOfNat domD,
       fieldOfNat (h0.w6.toNat % 2 ^ 32),
       fieldOfNat (h0.w6.toNat / 2 ^ 32),
       fieldOfNat (h0.w7.toNat % 2 ^ 32),
       fieldOfNat (h0.w7.toNat / 2 ^ 32)) := by
  have hlt24 : (if g % 32 < numBlake2bDomains then g % 32 else 0) < numBlake2bDomains := by
    split <;> unfold numBlake2bDomains at * <;> omega
  refine ⟨hlt24, ?_⟩
  let g32 : Fin 32 := ⟨g % 32, Nat.mod_lt _ (by decide)⟩
  have hx' : ∀ i < 5, xHi.getD i 0 = if (g32.val >>> i) % 2 == 1 then (1 : Goldilocks) else 0 := by
    intro i hi
    rw [hx i hi]
    have hbit : (g >>> i) % 2 = ((g % 32) >>> i) % 2 := by
      have h1 : ∀ n : Nat, (n >>> i) % 2 = if n.testBit i then 1 else 0 := by
        intro n
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
        have hlt2 : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases h0 : (n / 2 ^ i) % 2 = 1
        · simp [h0]
        · have : (n / 2 ^ i) % 2 = 0 := by omega
          simp [this]
      rw [h1 g, h1 (g % 32)]
      have h32 : (32 : Nat) = 2 ^ 5 := by decide
      rw [h32, Nat.testBit_mod_two_pow]
      simp [hi]
    simp only [g32, hbit]
  -- Evaluate the 5-bit equality indicator algebraically (0 recursion!)
  have hbitEq : ∀ a b : Bool,
      (if b then (if a then (1 : Goldilocks) else 0)
       else (1 : Goldilocks) - (if a then (1 : Goldilocks) else 0)) =
      if b == a then (1 : Goldilocks) else 0 := by
    intro a b
    cases a <;> cases b <;> decide
  have hwt : ∀ d : Nat, d < 32 →
      let eqBitF := fun (r : Goldilocks) (bit : Bool) => if bit then r else (1 : Goldilocks) - r
      (eqBitF (xHi.getD 0 0) ((d >>> 0) % 2 == 1) *
       eqBitF (xHi.getD 1 0) ((d >>> 1) % 2 == 1) *
       eqBitF (xHi.getD 2 0) ((d >>> 2) % 2 == 1) *
       eqBitF (xHi.getD 3 0) ((d >>> 3) % 2 == 1) *
       eqBitF (xHi.getD 4 0) ((d >>> 4) % 2 == 1)) =
      if d = g32.val then (1 : Goldilocks) else 0 := by
    intro d hd
    dsimp only
    rw [hx' 0 (by omega), hx' 1 (by omega), hx' 2 (by omega), hx' 3 (by omega), hx' 4 (by omega)]
    rw [hbitEq, hbitEq, hbitEq, hbitEq, hbitEq]
    have hmul01 : ∀ c1 c2 : Bool,
        (if c1 then (1 : Goldilocks) else 0) * (if c2 then (1 : Goldilocks) else 0) =
        if (c1 && c2) then (1 : Goldilocks) else 0 := by
      intro c1 c2; cases c1 <;> cases c2 <;> decide
    rw [hmul01, hmul01, hmul01, hmul01]
    have hiff : (((((d >>> 0) % 2 == 1) == ((g32.val >>> 0) % 2 == 1)) &&
                  (((d >>> 1) % 2 == 1) == ((g32.val >>> 1) % 2 == 1)) &&
                  (((d >>> 2) % 2 == 1) == ((g32.val >>> 2) % 2 == 1)) &&
                  (((d >>> 3) % 2 == 1) == ((g32.val >>> 3) % 2 == 1)) &&
                  (((d >>> 4) % 2 == 1) == ((g32.val >>> 4) % 2 == 1))) = true) ↔
        d = g32.val := by
      have hg32 := g32.isLt
      have hbit_eq : ∀ x y : Nat, ((x % 2 == 1) == (y % 2 == 1)) = true → x % 2 = y % 2 := by
        intro x y h
        have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy] at h ⊢
      simp only [Bool.and_eq_true, Nat.shiftRight_eq_div_pow]
      constructor
      · intro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
        have hb0 := hbit_eq _ _ h0
        have hb1 := hbit_eq _ _ h1
        have hb2 := hbit_eq _ _ h2
        have hb3 := hbit_eq _ _ h3
        have hb4 := hbit_eq _ _ h4
        simp only [Nat.pow_zero, Nat.pow_one, Nat.reducePow, Nat.div_one] at hb0 hb1 hb2 hb3 hb4
        omega
      · rintro rfl; simp
    by_cases hdeq : d = g32.val
    · rw [hiff.mpr hdeq]; simp [hdeq]
    · have hfalse : ((((d >>> 0) % 2 == 1) == ((g32.val >>> 0) % 2 == 1)) &&
                     (((d >>> 1) % 2 == 1) == ((g32.val >>> 1) % 2 == 1)) &&
                     (((d >>> 2) % 2 == 1) == ((g32.val >>> 2) % 2 == 1)) &&
                     (((d >>> 3) % 2 == 1) == ((g32.val >>> 3) % 2 == 1)) &&
                     (((d >>> 4) % 2 == 1) == ((g32.val >>> 4) % 2 == 1))) = false := by
        cases hc : ((((d >>> 0) % 2 == 1) == ((g32.val >>> 0) % 2 == 1)) &&
                    (((d >>> 1) % 2 == 1) == ((g32.val >>> 1) % 2 == 1)) &&
                    (((d >>> 2) % 2 == 1) == ((g32.val >>> 2) % 2 == 1)) &&
                    (((d >>> 3) % 2 == 1) == ((g32.val >>> 3) % 2 == 1)) &&
                    (((d >>> 4) % 2 == 1) == ((g32.val >>> 4) % 2 == 1)))
        · rfl
        · exact absurd (hiff.mp hc) hdeq
      simp only [hdeq, hfalse, Bool.false_eq_true, ↓reduceIte]
  -- Fold over `List.range 32`: only `d = g32.val` contributes!
  have hfold : ∀ (l : List Nat) (acc : Goldilocks × Goldilocks × Goldilocks × Goldilocks × Goldilocks)
      (f : Nat → Goldilocks × Goldilocks × Goldilocks × Goldilocks × Goldilocks),
      (∀ d ∈ l, d < 32) →
      (∀ d ∈ l, d ≠ g32.val → f d = (0, 0, 0, 0, 0)) →
      (l.count g32.val = 1 →
        l.foldl (fun (a0, a1, a2, a3, a4) d =>
          let (e0, e1, e2, e3, e4) := f d
          (a0 + e0, a1 + e1, a2 + e2, a3 + e3, a4 + e4)) acc =
        let (e0, e1, e2, e3, e4) := f g32.val
        (acc.1 + e0, acc.2.1 + e1, acc.2.2.1 + e2, acc.2.2.2.1 + e3, acc.2.2.2.2 + e4)) ∧
      (l.count g32.val = 0 →
        l.foldl (fun (a0, a1, a2, a3, a4) d =>
          let (e0, e1, e2, e3, e4) := f d
          (a0 + e0, a1 + e1, a2 + e2, a3 + e3, a4 + e4)) acc = acc) := by
    intro l
    induction l with
    | nil =>
      intro acc f _ _
      exact ⟨fun hc => by simp at hc, fun _ => rfl⟩
    | cons d rest ih =>
      intro acc f hlt hzero
      have hrest_lt : ∀ x ∈ rest, x < 32 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      have hrest_z : ∀ x ∈ rest, x ≠ g32.val → f x = (0, 0, 0, 0, 0) :=
        fun x hx => hzero x (List.mem_cons_of_mem _ hx)
      have hadd0 : ∀ x : Goldilocks, x + 0 = x := fun x =>
        toZMod_injective (by rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, add_zero])
      by_cases hd : d = g32.val
      · constructor
        · intro hc
          have hrc : rest.count g32.val = 0 := by
            simp only [List.count_cons, hd, beq_self_eq_true, ↓reduceIte] at hc; omega
          simp only [List.foldl_cons, hd]
          exact (ih _ f hrest_lt hrest_z).2 hrc
        · intro hc
          simp only [List.count_cons, hd, beq_self_eq_true, ↓reduceIte] at hc; omega
      · have hfd : f d = (0, 0, 0, 0, 0) := hzero d List.mem_cons_self hd
        have hstep_eq :
            (let (e0, e1, e2, e3, e4) := f d
             (acc.1 + e0, acc.2.1 + e1, acc.2.2.1 + e2, acc.2.2.2.1 + e3, acc.2.2.2.2 + e4)) = acc := by
          rw [hfd]; simp [hadd0]
        constructor
        · intro hc
          have hrc : rest.count g32.val = 1 := by
            simp only [List.count_cons, beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte] at hc; omega
          simp only [List.foldl_cons, hstep_eq]
          exact (ih acc f hrest_lt hrest_z).1 hrc
        · intro hc
          have hrc : rest.count g32.val = 0 := by
            simp only [List.count_cons, beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte] at hc; omega
          simp only [List.foldl_cons, hstep_eq]
          exact (ih acc f hrest_lt hrest_z).2 hrc
  rw [domH0LutTuple]
  dsimp only
  have h0add : ∀ x : Goldilocks, (0 : Goldilocks) + x = x := fun x =>
    toZMod_injective (by rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add])
  have h1mul : ∀ x : Goldilocks, (1 : Goldilocks) * x = x := fun x =>
    toZMod_injective (by rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, one_mul])
  have h0mul : ∀ x : Goldilocks, (0 : Goldilocks) * x = 0 := fun x =>
    toZMod_injective (by rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, zero_mul])
  have hcnt : (List.range 32).count g32.val = 1 := by
    rw [List.count_eq_one_of_mem (List.nodup_range)]
    exact List.mem_range.mpr g32.isLt
  let eqBitF := fun (r : Goldilocks) (bit : Bool) => if bit then r else (1 : Goldilocks) - r
  let termFn : Nat → Goldilocks × Goldilocks × Goldilocks × Goldilocks × Goldilocks := fun d =>
    let wt :=
      eqBitF (xHi.getD 0 0) ((d >>> 0) % 2 == 1) *
      eqBitF (xHi.getD 1 0) ((d >>> 1) % 2 == 1) *
      eqBitF (xHi.getD 2 0) ((d >>> 2) % 2 == 1) *
      eqBitF (xHi.getD 3 0) ((d >>> 3) % 2 == 1) *
      eqBitF (xHi.getD 4 0) ((d >>> 4) % 2 == 1)
    let domD := if d < numBlake2bDomains then d else 0
    let h0 := blake2bDomainH0 domD
    (wt * fieldOfNat domD,
     wt * fieldOfNat (h0.w6.toNat % 2 ^ 32),
     wt * fieldOfNat (h0.w6.toNat / 2 ^ 32),
     wt * fieldOfNat (h0.w7.toNat % 2 ^ 32),
     wt * fieldOfNat (h0.w7.toNat / 2 ^ 32))
  have hres := (hfold (List.range 32) (0, 0, 0, 0, 0) termFn
    (fun d hd => List.mem_range.mp hd)
    (fun d hd hne => by
      dsimp only [termFn, eqBitF]
      have hw := hwt d (List.mem_range.mp hd)
      simp only [hne, ↓reduceIte] at hw
      rw [hw]; simp [h0mul])).1 hcnt
  change (List.range 32).foldl (fun (a0, a1, a2, a3, a4) d =>
    let (e0, e1, e2, e3, e4) := termFn d
    (a0 + e0, a1 + e1, a2 + e2, a3 + e3, a4 + e4)) (0, 0, 0, 0, 0) = _
  rw [hres]
  dsimp only [termFn, eqBitF]
  have hw1 := hwt g32.val g32.isLt
  simp only [↓reduceIte] at hw1
  rw [hw1]
  simp [h0add, h1mul, g32]

/-! ### 3.3 Exact Per-Chip Algebraic Soundness (`s_Rom`, `s_Mem`, `d_pack`, `d_chain`, `s_CPU`) -/

theorem sRomResiduals_length (w : MacroRow Goldilocks) : (sRomResiduals w).length = 8 := by
  simp [sRomResiduals]

theorem dPackResiduals_length (w : MacroRow Goldilocks) :
    (dPackResiduals inv2Base inv256Base w).length = 30 := by
  simp [dPackResiduals, dPackResidualsWith]

theorem dChainResiduals_length (w : MacroRow Goldilocks) : (dChainResiduals w).length = 32 := by
  simp [dChainResiduals, dChainResidualsWith]

/-- Clean exact `s_Rom` algebraic soundness lemma (parameterized by `blk < 8192`, which is
enforced on the bus by `TAG_ROM_BLK_AUTH` + `d_chain(is_rom_blk=1)`!):
1. `pc = pcB0 + 256 * pcB1 < 65536`,
2. `blk = pc / 8` and `slot = pc % 8`,
3. `imm = lo32(ib) + 2^32 * hi32(ib) < Goldilocks.order` (exact canonical `< p`!). -/
theorem sRom_row_sound_of_blk_lt (w : MacroRow Goldilocks) (hsRom : selRom w = 1)
    (hres : ∀ r ∈ sRomResiduals w, r = Goldilocks.zero)
    (pcB0 pcB1 blk : Nat) (ib : Fin 8 → Nat)
    (hpcB0 : pcB0 < 256) (hpcB1 : pcB1 < 256) (hblk_lt : blk < 8192)
    (hib : ∀ j, ib j < 256)
    (hwPcB0 : w 0 1 = Goldilocks.ofNat pcB0) (hwPcB1 : w 0 2 = Goldilocks.ofNat pcB1)
    (hwBlk : w 0 4 = Goldilocks.ofNat blk)
    (hwIb : ∀ j : Fin 8, w 1 ⟨j.val, by omega⟩ = Goldilocks.ofNat (ib j)) :
    let pc := pcB0 + 256 * pcB1
    let immNat := lo32Nat ib + 2 ^ 32 * hi32Nat ib
    pc < 65536 ∧
    w 0 0 = Goldilocks.ofNat pc ∧
    blk = pc / 8 ∧
    w 0 5 = Goldilocks.ofNat (pc % 8) ∧
    immNat < Goldilocks.order := by
  have hmem : ∀ i (hi : i < 8),
      (sRomResiduals w)[i]'(by rw [sRomResiduals_length]; exact hi) = Goldilocks.zero :=
    fun i hi => hres _ (List.getElem_mem (by rw [sRomResiduals_length]; exact hi))
  have hr0 : w 0 0 = w 0 1 + fieldOfNat 256 * w 0 2 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsRom (hmem 0 (by decide)))
  have hr1 : w 0 0 = fieldOfNat 8 * w 0 4 + w 0 5 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsRom (hmem 1 (by decide)))
  have hsb : ∀ c : Fin 3, w 0 ⟨6 + c.val, by omega⟩ = 0 ∨ w 0 ⟨6 + c.val, by omega⟩ = 1 := fun c => by
    have hraw := hmem (2 + c.val) (by omega)
    fin_cases c <;> (
      simp only [sRomResiduals, List.getElem_cons_succ, List.getElem_cons_zero] at hraw
      exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsRom (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hraw
        simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))))
  have hr5 : w 0 5 = w 0 6 + fieldOfNat 2 * w 0 7 + fieldOfNat 4 * w 0 8 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsRom (hmem 5 (by decide)))
  have hr6 : (fieldOfNat 0xFFFFFFFF - hi32 (fun j : Fin 8 => w 1 ⟨j.val, by omega⟩)) * w 1 8 -
      w 1 9 = Goldilocks.zero :=
    gl_mul_eq_zero_of_one hsRom (hmem 6 (by decide))
  have hr7 : lo32 (fun j : Fin 8 => w 1 ⟨j.val, by omega⟩) * ((1 : Goldilocks) - w 1 9) =
      Goldilocks.zero := by
    have hraw := hmem 7 (by decide)
    simp only [sRomResiduals, List.getElem_cons_succ, List.getElem_cons_zero] at hraw
    exact gl_mul_eq_zero_of_one hsRom (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hraw
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))
  have hpc_eq : w 0 0 = Goldilocks.ofNat (pcB0 + 256 * pcB1) := by
    apply toZMod_injective
    rw [hr0, hwPcB0, hwPcB1, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat,
      toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    push_cast; ring
  have hslot_ex : ∃ s : Nat, s < 8 ∧ w 0 5 = Goldilocks.ofNat s := by
    have h0 : w 0 6 = 0 ∨ w 0 6 = 1 := hsb 0
    have h1 : w 0 7 = 0 ∨ w 0 7 = 1 := hsb 1
    have h2 : w 0 8 = 0 ∨ w 0 8 = 1 := hsb 2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨0, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨4, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨2, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨6, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨1, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨5, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨3, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨7, by decide, by rw [hr5, h0, h1, h2]; decide⟩
  obtain ⟨slot, hslot_lt, hslot_eq⟩ := hslot_ex
  have hpc_eq_8 : pcB0 + 256 * pcB1 = 8 * blk + slot := by
    apply gl_ofNat_inj_of_lt
    · unfold Goldilocks.order; omega
    · unfold Goldilocks.order; omega
    · apply toZMod_injective
      have h := congrArg Goldilocks.toZMod (hpc_eq.symm.trans hr1)
      rw [hwBlk, hslot_eq, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat,
        toZMod_ofNat, toZMod_ofNat, toZMod_ofNat] at h
      rw [toZMod_ofNat, toZMod_ofNat]
      push_cast at h ⊢; exact h
  have hlo_eq : lo32 (fun j : Fin 8 => w 1 ⟨j.val, by omega⟩) = Goldilocks.ofNat (lo32Nat ib) := by
    apply toZMod_injective
    rw [toZMod_lo32 _ ib (fun j => by rw [hwIb j, toZMod_ofNat]), toZMod_ofNat]
  have hhi_eq : hi32 (fun j : Fin 8 => w 1 ⟨j.val, by omega⟩) = Goldilocks.ofNat (hi32Nat ib) := by
    apply toZMod_injective
    rw [toZMod_hi32 _ ib (fun j => by rw [hwIb j, toZMod_ofNat]), toZMod_ofNat]
  rw [hhi_eq] at hr6
  rw [hlo_eq] at hr7
  have hcanon := gl_canon_u64_lt_order (lo32Nat ib) (hi32Nat ib) (w 1 8) (w 1 9)
    (lo32Nat_lt ib hib) (hi32Nat_lt ib hib) hr6 hr7
  refine ⟨by omega, hpc_eq, by omega, ?_, hcanon⟩
  rw [hslot_eq]; exact congrArg Goldilocks.ofNat (by omega)

/-- **`s_Mem` Algebraic Soundness:**
Whenever `selMem w = 1`, `sMemResiduals w = 0`, and the `5` `TAG_XOR` byte checks hold
(`ab0, ab1, fb0, fb1, fb2 < 256`), then `addr < 65536` and `finalTs < 2^24`! -/
theorem sMem_row_sound (w : MacroRow Goldilocks) (hsMem : selMem w = 1)
    (hres : ∀ r ∈ sMemResiduals w, r = Goldilocks.zero)
    (ab0 ab1 fb0 fb1 fb2 : Nat)
    (hab0 : ab0 < 256) (hab1 : ab1 < 256) (hfb0 : fb0 < 256) (hfb1 : fb1 < 256) (hfb2 : fb2 < 256)
    (hwAb0 : w 0 1 = Goldilocks.ofNat ab0) (hwAb1 : w 0 2 = Goldilocks.ofNat ab1)
    (hwFb0 : w 0 4 = Goldilocks.ofNat fb0) (hwFb1 : w 0 5 = Goldilocks.ofNat fb1)
    (hwFb2 : w 0 6 = Goldilocks.ofNat fb2) :
    ab0 + 256 * ab1 < 65536 ∧
    fb0 + 256 * fb1 + 65536 * fb2 < 2 ^ 24 ∧
    w 0 0 = Goldilocks.ofNat (ab0 + 256 * ab1) ∧
    w 0 3 = Goldilocks.ofNat (fb0 + 256 * fb1 + 65536 * fb2) := by
  have hr0 : w 0 0 = w 0 1 + fieldOfNat 256 * w 0 2 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMem (hres _ (by simp [sMemResiduals, sMemResidualsWith])))
  have hr1 : w 0 3 = w 0 4 + fieldOfNat 256 * w 0 5 + fieldOfNat 65536 * w 0 6 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMem (hres _ (by simp [sMemResiduals, sMemResidualsWith])))
  refine ⟨by omega, by omega, ?_, ?_⟩
  · apply toZMod_injective
    rw [hr0, hwAb0, hwAb1, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat,
      toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    push_cast; ring
  · apply toZMod_injective
    rw [hr1, hwFb0, hwFb1, hwFb2, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
      toZMod_fieldOfNat, toZMod_fieldOfNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    push_cast; ring

/-- **`d_pack` Algebraic Soundness (All 5 Modes `0..4`, Zero Wraparound):**
Whenever `selDPack w = 1`, `dPackResiduals inv2Base inv256Base w = 0`, all `16` bytes are `< 256`,
and for `mode = 3` `q0 < 128` (from `TAG_XOR(q0, 128, q0 + 128)` via `xor_128_eq_add_implies_lt_128`),
the `d_pack` row implements exact `UInt64` packing / `SPLIT_U64` (`u32`, `byte`, `bit`)! -/
theorem dPack_row_sound (w : MacroRow Goldilocks) (hsDp : selDPack w = 1)
    (hres : ∀ r ∈ dPackResiduals inv2Base inv256Base w, r = Goldilocks.zero)
    (b0 b1 : Fin 8 → Nat) (hb0 : ∀ j, b0 j < 256) (hb1 : ∀ j, b1 j < 256)
    (hw0 : ∀ j : Fin 8, w 0 ⟨j.val, by omega⟩ = Goldilocks.ofNat (b0 j))
    (hw1 : ∀ j : Fin 8, w 0 ⟨8 + j.val, by omega⟩ = Goldilocks.ofNat (b1 j))
    (hq0_lt : w 2 3 = 1 → (w 1 5).toNat < 128) :
    let w0Nat := lo32Nat b0 + 2 ^ 32 * hi32Nat b0
    let w1Nat := lo32Nat b1 + 2 ^ 32 * hi32Nat b1
    (w 1 6 = Goldilocks.ofNat 0 ∧ w0Nat < Goldilocks.order ∧ w1Nat < Goldilocks.order ∧
       w 1 8 = Goldilocks.ofNat w0Nat ∧ w 1 9 = Goldilocks.ofNat w1Nat ∧
       w 2 6 = w 2 5 ∧ w 2 7 = 0 ∧ w 1 10 = 0) ∨
    (w 1 6 = Goldilocks.ofNat 1 ∧ w0Nat < Goldilocks.order ∧
       w 1 8 = Goldilocks.ofNat w0Nat ∧ w 1 9 = 0 ∧ w 1 10 = 0 ∧
       w 2 6 = Goldilocks.ofNat (w0Nat % 2 ^ 32) ∧ w 2 7 = Goldilocks.ofNat (w0Nat / 2 ^ 32)) ∨
    (w 1 6 = Goldilocks.ofNat 2 ∧ w0Nat < Goldilocks.order ∧
       w 1 8 = Goldilocks.ofNat w0Nat ∧ w 1 9 = 0 ∧ w 1 10 = 0 ∧
       w 2 6 = Goldilocks.ofNat (w0Nat % 256) ∧ w 2 7 = Goldilocks.ofNat (w0Nat / 256)) ∨
    (w 1 6 = Goldilocks.ofNat 3 ∧ w0Nat < Goldilocks.order ∧
       w 1 8 = Goldilocks.ofNat w0Nat ∧ w 1 9 = 0 ∧ w 1 10 = 0 ∧
       w 2 6 = Goldilocks.ofNat (w0Nat % 2) ∧ w 2 7 = Goldilocks.ofNat (w0Nat / 2)) ∨
    (w 1 6 = Goldilocks.ofNat 4 ∧
       w 1 8 = Goldilocks.ofNat (lo32Nat b0) ∧ w 1 9 = Goldilocks.ofNat (hi32Nat b0) ∧
       w 2 6 = Goldilocks.ofNat (lo32Nat b1) ∧ w 2 7 = Goldilocks.ofNat (hi32Nat b1) ∧
       w 1 10 = w 2 5) := by
  have hmem : ∀ i (hi : i < 30),
      (dPackResiduals inv2Base inv256Base w)[i]'(by rw [dPackResiduals_length]; exact hi) = Goldilocks.zero :=
    fun i hi => hres _ (List.getElem_mem (by rw [dPackResiduals_length]; exact hi))
  have hlo0 : lo32 (fun j : Fin 8 => w 0 ⟨j.val, by omega⟩) = Goldilocks.ofNat (lo32Nat b0) :=
    toZMod_injective (by rw [toZMod_lo32 _ b0 (fun j => by rw [hw0 j, toZMod_ofNat]), toZMod_ofNat])
  have hhi0 : hi32 (fun j : Fin 8 => w 0 ⟨j.val, by omega⟩) = Goldilocks.ofNat (hi32Nat b0) :=
    toZMod_injective (by rw [toZMod_hi32 _ b0 (fun j => by rw [hw0 j, toZMod_ofNat]), toZMod_ofNat])
  have hlo1 : lo32 (fun j : Fin 8 => w 0 ⟨8 + j.val, by omega⟩) = Goldilocks.ofNat (lo32Nat b1) :=
    toZMod_injective (by rw [toZMod_lo32 _ b1 (fun j => by rw [hw1 j, toZMod_ofNat]), toZMod_ofNat])
  have hhi1 : hi32 (fun j : Fin 8 => w 0 ⟨8 + j.val, by omega⟩) = Goldilocks.ofNat (hi32Nat b1) :=
    toZMod_injective (by rw [toZMod_hi32 _ b1 (fun j => by rw [hw1 j, toZMod_ofNat]), toZMod_ofNat])
  have hw0_eq : lo32 (fun j : Fin 8 => w 0 ⟨j.val, by omega⟩) +
      fieldOfNat (2 ^ 32) * hi32 (fun j : Fin 8 => w 0 ⟨j.val, by omega⟩) =
      Goldilocks.ofNat (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) := by
    apply toZMod_injective
    rw [hlo0, hhi0, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat,
      toZMod_ofNat, toZMod_ofNat]
    push_cast; ring
  have hw1_eq : lo32 (fun j : Fin 8 => w 0 ⟨8 + j.val, by omega⟩) +
      fieldOfNat (2 ^ 32) * hi32 (fun j : Fin 8 => w 0 ⟨8 + j.val, by omega⟩) =
      Goldilocks.ofNat (lo32Nat b1 + 2 ^ 32 * hi32Nat b1) := by
    apply toZMod_injective
    rw [hlo1, hhi1, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat,
      toZMod_ofNat, toZMod_ofNat]
    push_cast; ring
  -- Unpack `moh[0..4]` Boolean & sum = 1 → unique active mode `k ∈ 0..4`!
  have hmoh_bool : ∀ k : Fin 5, w 2 ⟨k.val, by omega⟩ = 0 ∨ w 2 ⟨k.val, by omega⟩ = 1 := fun k => by
    have hraw := hmem k.val (by omega)
    fin_cases k <;> (
      simp only [dPackResiduals, dPackResidualsWith, List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, List.getElem_cons_zero,
        List.getElem_cons_succ] at hraw
      exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDp (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hraw
        simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))))
  -- Helper to extract tail residual `i` (`i ∈ 0..24`, index `5 + i` in `dPackResiduals`)
  have htail : ∀ (i : Nat) (hi : i < 25),
      (dPackResiduals inv2Base inv256Base w)[5 + i]'(by rw [dPackResiduals_length]; omega) = Goldilocks.zero :=
    fun i hi => hmem (5 + i) (by omega)
  have hsum : w 2 0 + w 2 1 + w 2 2 + w 2 3 + w 2 4 = 1 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsDp (htail 0 (by decide)))
  have hmode : w 1 6 = w 2 1 + fieldOfNat 2 * w 2 2 + fieldOfNat 3 * w 2 3 + fieldOfNat 4 * w 2 4 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsDp (htail 1 (by decide)))
  -- Split on the 5 one-hot cases of `(w 2 0, w 2 1, w 2 2, w 2 3, w 2 4)`
  have hoh : (w 2 0 = 1 ∧ w 2 1 = 0 ∧ w 2 2 = 0 ∧ w 2 3 = 0 ∧ w 2 4 = 0) ∨
             (w 2 0 = 0 ∧ w 2 1 = 1 ∧ w 2 2 = 0 ∧ w 2 3 = 0 ∧ w 2 4 = 0) ∨
             (w 2 0 = 0 ∧ w 2 1 = 0 ∧ w 2 2 = 1 ∧ w 2 3 = 0 ∧ w 2 4 = 0) ∨
             (w 2 0 = 0 ∧ w 2 1 = 0 ∧ w 2 2 = 0 ∧ w 2 3 = 1 ∧ w 2 4 = 0) ∨
             (w 2 0 = 0 ∧ w 2 1 = 0 ∧ w 2 2 = 0 ∧ w 2 3 = 0 ∧ w 2 4 = 1) := by
    have h0 : w 2 0 = 0 ∨ w 2 0 = 1 := hmoh_bool 0
    have h1 : w 2 1 = 0 ∨ w 2 1 = 1 := hmoh_bool 1
    have h2 : w 2 2 = 0 ∨ w 2 2 = 1 := hmoh_bool 2
    have h3 : w 2 3 = 0 ∨ w 2 3 = 1 := hmoh_bool 3
    have h4 : w 2 4 = 0 ∨ w 2 4 = 1 := hmoh_bool 4
    have hsumZ := congrArg Goldilocks.toZMod hsum
    simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_one] at hsumZ
    have hne : ∀ n : Nat, 2 ≤ n → n ≤ 5 → ((n : Nat) : GoldilocksField) ≠ 1 := by
      intro n h2' h5' hEq
      have hv := congrArg ZMod.val hEq
      have hp : 5 < Goldilocks.order := by unfold Goldilocks.order; omega
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one] at hv
      omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
    all_goals
      simp only [h0, h1, h2, h3, h4, Goldilocks.toZMod_zero, Goldilocks.toZMod_one, add_zero, zero_add] at hsumZ
      first
        | exact Or.inl ⟨h0, h1, h2, h3, h4⟩
        | exact Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3, h4⟩)))
        | exact absurd hsumZ zero_ne_one
        | (exfalso; exact hne 2 (by decide) (by decide) (by push_cast; linear_combination hsumZ))
        | (exfalso; exact hne 3 (by decide) (by decide) (by push_cast; linear_combination hsumZ))
        | (exfalso; exact hne 4 (by decide) (by decide) (by push_cast; linear_combination hsumZ))
        | (exfalso; exact hne 5 (by decide) (by decide) (by push_cast; linear_combination hsumZ))
  -- Common `chk0, chk1` equations
  have hchk0_raw := gl_mul_eq_zero_of_one hsDp (htail 2 (by decide))
  have hlo0_raw := htail 3 (by decide)
  have hchk1_raw := gl_mul_eq_zero_of_one hsDp (htail 4 (by decide))
  have hlo1_raw := htail 5 (by decide)
  have hbit_raw := htail 6 (by decide)
  have hmod3_b0 := htail 7 (by decide)
  have hcan_in0 := htail 8 (by decide)
  have hm0_in1 := htail 9 (by decide)
  have hm123_in1 := htail 10 (by decide)
  have hcan_ex := htail 11 (by decide)
  have hm0_o0 := htail 12 (by decide)
  have hm0_o1 := htail 13 (by decide)
  have hm1_o0 := htail 14 (by decide)
  have hm1_o1 := htail 15 (by decide)
  have hm2_o0 := htail 16 (by decide)
  have hm2_o1 := htail 17 (by decide)
  have hm3_o0 := htail 18 (by decide)
  have hm3_o1 := htail 19 (by decide)
  have hm4_i0 := htail 20 (by decide)
  have hm4_i1 := htail 21 (by decide)
  have hm4_o0 := htail 22 (by decide)
  have hm4_o1 := htail 23 (by decide)
  have hm4_ex := htail 24 (by decide)
  have hmoh0 : w 2 ⟨(0 : Fin 5).val, by omega⟩ = w 2 0 := rfl
  have hmoh1 : w 2 ⟨(1 : Fin 5).val, by omega⟩ = w 2 1 := rfl
  have hmoh2 : w 2 ⟨(2 : Fin 5).val, by omega⟩ = w 2 2 := rfl
  have hmoh3 : w 2 ⟨(3 : Fin 5).val, by omega⟩ = w 2 3 := rfl
  have hmoh4 : w 2 ⟨(4 : Fin 5).val, by omega⟩ = w 2 4 := rfl
  simp only [dPackResiduals, dPackResidualsWith, List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.getElem_cons_zero,
    List.getElem_cons_succ, hmoh0, hmoh1, hmoh2, hmoh3, hmoh4] at hchk0_raw hlo0_raw hchk1_raw hlo1_raw hbit_raw hmod3_b0 hcan_in0 hm0_in1 hm123_in1 hcan_ex hm0_o0 hm0_o1 hm1_o0 hm1_o1 hm2_o0 hm2_o1 hm3_o0 hm3_o1 hm4_i0 hm4_i1 hm4_o0 hm4_o1 hm4_ex
  have hcanon0_ok : w 2 0 + w 2 1 + w 2 2 + w 2 3 = 1 →
      lo32Nat b0 + 2 ^ 32 * hi32Nat b0 < Goldilocks.order := fun hc1 => by
    have hchk0 : (fieldOfNat 0xFFFFFFFF - Goldilocks.ofNat (hi32Nat b0)) * w 1 0 - w 1 1 =
        Goldilocks.zero := by simpa [hhi0] using hchk0_raw
    have hlo0' : Goldilocks.ofNat (lo32Nat b0) * ((1 : Goldilocks) - w 1 1) = Goldilocks.zero := by
      have hz := congrArg Goldilocks.toZMod hlo0_raw
      rw [hsDp, hlo0, hc1] at hz
      apply toZMod_injective
      simpa [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, gl_toZMod_zero, mul_assoc] using hz
    exact gl_canon_u64_lt_order (lo32Nat b0) (hi32Nat b0) (w 1 0) (w 1 1)
      (lo32Nat_lt b0 hb0) (hi32Nat_lt b0 hb0) hchk0 hlo0'
  have hdiv256 : (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) % 256 = b0 0 ∧
      (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) / 256 =
        b0 1 + 256 * b0 2 + 65536 * b0 3 + 2 ^ 24 * hi32Nat b0 := by
    have h0 := hb0 0; have h1 := hb0 1; have h2 := hb0 2; have h3 := hb0 3
    unfold lo32Nat; omega
  rcases hoh with ⟨m0, m1, m2, m3, m4⟩ | ⟨m0, m1, m2, m3, m4⟩ | ⟨m0, m1, m2, m3, m4⟩ |
                  ⟨m0, m1, m2, m3, m4⟩ | ⟨m0, m1, m2, m3, m4⟩
  · -- Mode 0: `B2_FEED_VAL_PAIR`
    left
    have hcan1 : w 2 0 + w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m0, m1, m2, m3]; decide
    have hw1_lt : lo32Nat b1 + 2 ^ 32 * hi32Nat b1 < Goldilocks.order := by
      have hchk1 : (fieldOfNat 0xFFFFFFFF - Goldilocks.ofNat (hi32Nat b1)) * w 1 2 - w 1 3 =
          Goldilocks.zero := by simpa [hhi1] using hchk1_raw
      have hlo1' : Goldilocks.ofNat (lo32Nat b1) * ((1 : Goldilocks) - w 1 3) = Goldilocks.zero := by
        have hz := congrArg Goldilocks.toZMod hlo1_raw
        rw [hsDp, hlo1, m0] at hz
        apply toZMod_injective
        simpa [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, gl_toZMod_zero, mul_assoc] using hz
      exact gl_canon_u64_lt_order (lo32Nat b1) (hi32Nat b1) (w 1 2) (w 1 3)
        (lo32Nat_lt b1 hb1) (hi32Nat_lt b1 hb1) hchk1 hlo1'
    refine ⟨by rw [hmode, m1, m2, m3, m4]; decide,
      hcanon0_ok hcan1, hw1_lt, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hw0_eq]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_in0)
    · rw [← hw1_eq]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m0]; decide) hm0_in1)
    · exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m0]; decide) hm0_o0)
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, m0]; decide) hm0_o1
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_ex
  · -- Mode 1: `SPLIT_U32`
    right; left
    have hcan1 : w 2 0 + w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m0, m1, m2, m3]; decide
    have hm123 : w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m1, m2, m3]; decide
    have hlo_lt := lo32Nat_lt b0 hb0
    have hmod_eq : (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) % 2 ^ 32 = lo32Nat b0 := by omega
    have hdiv_eq : (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) / 2 ^ 32 = hi32Nat b0 := by omega
    refine ⟨by rw [hmode, m1, m2, m3, m4]; decide,
      hcanon0_ok hcan1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hw0_eq]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_in0)
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hm123]; decide) hm123_in1
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_ex
    · rw [hmod_eq, ← hlo0]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m1]; decide) hm1_o0)
    · rw [hdiv_eq, ← hhi0]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m1]; decide) hm1_o1)
  · -- Mode 2: `SPLIT_BYTE`
    right; right; left
    have hcan1 : w 2 0 + w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m0, m1, m2, m3]; decide
    have hm123 : w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m1, m2, m3]; decide
    have ho0 : w 2 6 = Goldilocks.ofNat (b0 0) := by
      rw [← hw0 0]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m2]; decide) hm2_o0)
    have ho1_eq : w 2 7 = (Goldilocks.ofNat (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) - Goldilocks.ofNat (b0 0)) * inv256Base := by
      rw [← hw0_eq, ← hw0 0]
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m2]; decide) hm2_o1)
    have ho1 : w 2 7 = Goldilocks.ofNat ((lo32Nat b0 + 2 ^ 32 * hi32Nat b0) / 256) := by
      set x := lo32Nat b0 + 2 ^ 32 * hi32Nat b0
      set q := x / 256
      have hdecomp : x = b0 0 + 256 * q := by
        have := hdiv256.1; omega
      have hinv := congrArg Goldilocks.toZMod gl_inv256_mul_256
      rw [Goldilocks.toZMod_mul, toZMod_ofNat, Goldilocks.toZMod_one] at hinv
      apply toZMod_injective
      rw [ho1_eq, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, hdecomp]
      push_cast
      linear_combination (q : GoldilocksField) * hinv
    refine ⟨by rw [hmode, m1, m2, m3, m4]; decide,
      hcanon0_ok hcan1, ?_, ?_, ?_, by rw [hdiv256.1]; exact ho0, ho1⟩
    · rw [← hw0_eq]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_in0)
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hm123]; decide) hm123_in1
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_ex
  · -- Mode 3: `SPLIT_BIT`
    right; right; right; left
    have hcan1 : w 2 0 + w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m0, m1, m2, m3]; decide
    have hm123 : w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m1, m2, m3]; decide
    have hbit_bool : w 1 4 = 0 ∨ w 1 4 = 1 :=
      gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDp (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hbit_raw
        simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
    have hb0_eq : Goldilocks.ofNat (b0 0) = fieldOfNat 2 * w 1 5 + w 1 4 := by
      rw [← hw0 0]
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m3]; decide) hmod3_b0)
    have hq_lt : (w 1 5).toNat < 128 := hq0_lt m3
    have hbit_nat : b0 0 = 2 * (w 1 5).toNat + (w 1 4).toNat ∧ (w 1 4).toNat < 2 := by
      have hb_lt : (w 1 4).toNat < 2 := by
        rcases hbit_bool with h | h <;> rw [h] <;> decide
      have heq_n : b0 0 = 2 * (w 1 5).toNat + (w 1 4).toNat := by
        apply gl_ofNat_inj_of_lt
        · have := hb0 0; unfold Goldilocks.order; omega
        · unfold Goldilocks.order; omega
        · apply toZMod_injective
          have h := congrArg Goldilocks.toZMod hb0_eq
          rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat] at h
          have hw5 : Goldilocks.toZMod (w 1 5) = ((w 1 5).toNat : GoldilocksField) := by
            rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
          have hw4 : Goldilocks.toZMod (w 1 4) = ((w 1 4).toNat : GoldilocksField) := by
            rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
          rw [hw5, hw4] at h
          rw [toZMod_ofNat, toZMod_ofNat]
          push_cast; exact h
      exact ⟨heq_n, hb_lt⟩
    have hmod2 : (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) % 2 = (w 1 4).toNat := by
      have h1 := hdiv256.1; have h2 := hbit_nat.1; have h3 := hbit_nat.2; omega
    have hbit_ofNat : w 1 4 = Goldilocks.ofNat (w 1 4).toNat := by
      apply toZMod_injective
      rw [toZMod_ofNat, gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
    have ho0 : w 2 6 = Goldilocks.ofNat ((lo32Nat b0 + 2 ^ 32 * hi32Nat b0) % 2) := by
      rw [hmod2, ← hbit_ofNat]
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m3]; decide) hm3_o0)
    have ho1_eq : w 2 7 = (Goldilocks.ofNat (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) - Goldilocks.ofNat ((lo32Nat b0 + 2 ^ 32 * hi32Nat b0) % 2)) * inv2Base := by
      rw [← hw0_eq, hmod2, ← hbit_ofNat]
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m3]; decide) hm3_o1)
    have ho1 : w 2 7 = Goldilocks.ofNat ((lo32Nat b0 + 2 ^ 32 * hi32Nat b0) / 2) := by
      set x := lo32Nat b0 + 2 ^ 32 * hi32Nat b0
      set r := x % 2
      set q := x / 2
      have hdecomp : x = r + 2 * q := by omega
      have hinv := congrArg Goldilocks.toZMod gl_inv2_mul_two
      rw [Goldilocks.toZMod_mul, toZMod_ofNat, Goldilocks.toZMod_one] at hinv
      apply toZMod_injective
      rw [ho1_eq, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, hdecomp]
      push_cast
      linear_combination (q : GoldilocksField) * hinv
    refine ⟨by rw [hmode, m1, m2, m3, m4]; decide,
      hcanon0_ok hcan1, ?_, ?_, ?_, ho0, ho1⟩
    · rw [← hw0_eq]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_in0)
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hm123]; decide) hm123_in1
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_ex
  · -- Mode 4: `B2_FEED_U32_PAIR`
    right; right; right; right
    have hm4_one : selDPack w * w 2 4 = 1 := by rw [hsDp, m4]; decide
    refine ⟨by rw [hmode, m1, m2, m3, m4]; decide,
      by rw [← hlo0]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hm4_one hm4_i0),
      by rw [← hhi0]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hm4_one hm4_i1),
      by rw [← hlo1]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hm4_one hm4_o0),
      by rw [← hhi1]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hm4_one hm4_o1),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hm4_one hm4_ex)⟩

/-- **`d_chain` ROM-Block Algebraic Soundness (`#1238`):**
Whenever `selDChain w = 1`, `dChainResiduals w = 0`, and `isRomBlk = w 2 6 = 1`, then:
- `hasB2In = 1`, `hasStateMsg = 0`, `domId = 0` (`DOM_WHIR_TX_INIT`),
- `tLo = 128 * (romBlkIdx + 1)`, `f0 = romIsLast ∈ {0, 1}`,
- `isRomFirst = isFirst ∈ {0, 1}`, and `isFirst = 1 → romBlkIdx = 0 ∧ w[0][0..11] = H0[0..5]`! -/
theorem dChain_rom_blk_sound (w : MacroRow Goldilocks) (hsDc : selDChain w = 1)
    (hres : ∀ r ∈ dChainResiduals w, r = Goldilocks.zero) (hRomBlk : w 2 6 = 1) :
    w 2 7 = 1 ∧ w 2 5 = 0 ∧ w 2 8 = 0 ∧
    (w 2 1 = 0 ∨ w 2 1 = 1) ∧
    (w 2 4 = 0 ∨ w 2 4 = 1) ∧
    w 2 14 = w 2 4 ∧
    w 2 0 = fieldOfNat 128 * (w 2 12 + 1) ∧
    w 2 1 = w 2 13 ∧
    (w 2 4 = 1 → w 2 12 = 0 ∧
      ∀ k : Fin 6,
        w 0 ⟨2 * k.val, by omega⟩ = fieldOfNat ((blake2bFixedH0Word k).toNat % 2 ^ 32) ∧
        w 0 ⟨2 * k.val + 1, by omega⟩ = fieldOfNat ((blake2bFixedH0Word k).toNat / 2 ^ 32)) := by
  have hflag : ∀ fl ∈ [w 2 1, w 2 4, w 2 5, w 2 6, w 2 7, w 2 13, w 2 14],
      fl = 0 ∨ fl = 1 := fun fl hfl => by
    have hraw : selDChain w * fl * (fl - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold dChainResiduals dChainResidualsWith
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨fl, hfl, rfl⟩))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDc (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hraw
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hf0 : w 2 1 = 0 ∨ w 2 1 = 1 := hflag _ (by simp)
  have hfirst : w 2 4 = 0 ∨ w 2 4 = 1 := hflag _ (by simp)
  have hst : w 2 5 = 0 ∨ w 2 5 = 1 := hflag _ (by simp)
  have hb2 : w 2 7 = 0 ∨ w 2 7 = 1 := hflag _ (by simp)
  have hrf : w 2 14 = 0 ∨ w 2 14 = 1 := hflag _ (by simp)
  have hlogic : ∀ r ∈
      [ selDChain w * w 2 7 * w 2 5,
        selDChain w * ((1 : Goldilocks) - w 2 7) * w 2 4,
        selDChain w * ((1 : Goldilocks) - w 2 7) * w 2 6,
        selDChain w * w 2 14 * ((1 : Goldilocks) - w 2 6),
        selDChain w * w 2 14 * ((1 : Goldilocks) - w 2 4),
        selDChain w * (w 2 6 - w 2 14) * w 2 4,
        selDChain w * ((1 : Goldilocks) - w 2 6) * w 2 12,
        selDChain w * w 2 4 * w 2 12,
        selDChain w * w 2 6 * (w 2 0 - fieldOfNat 128 * (w 2 12 + 1)),
        selDChain w * w 2 6 * (w 2 1 - w 2 13),
        selDChain w * w 2 6 * w 2 8,
        selDChain w * w 2 4 * (w 2 15 - w 2 8),
        selDChain w * ((1 : Goldilocks) - w 2 4) * (w 2 15 - w 2 3) ], r = Goldilocks.zero := fun r hr => by
    refine hres _ ?_
    unfold dChainResiduals dChainResidualsWith
    exact List.mem_append_left _ (List.mem_append_right _ hr)
  have h7 : selDChain w * w 2 7 * w 2 5 = Goldilocks.zero := hlogic _ (by simp)
  have h9 : selDChain w * ((1 : Goldilocks) - w 2 7) * w 2 6 = Goldilocks.zero := hlogic _ (by simp)
  have h11 : selDChain w * w 2 14 * ((1 : Goldilocks) - w 2 4) = Goldilocks.zero := hlogic _ (by simp)
  have h12 : selDChain w * (w 2 6 - w 2 14) * w 2 4 = Goldilocks.zero := hlogic _ (by simp)
  have h14 : selDChain w * w 2 4 * w 2 12 = Goldilocks.zero := hlogic _ (by simp)
  have h15 : selDChain w * w 2 6 * (w 2 0 - fieldOfNat 128 * (w 2 12 + 1)) = Goldilocks.zero := hlogic _ (by simp)
  have h16 : selDChain w * w 2 6 * (w 2 1 - w 2 13) = Goldilocks.zero := hlogic _ (by simp)
  have h17 : selDChain w * w 2 6 * w 2 8 = Goldilocks.zero := hlogic _ (by simp)
  -- `hasB2In = 1` from `(1 - hasB2In) * isRomBlk = 0`
  have hb2_1 : w 2 7 = 1 := by
    rcases hb2 with h0 | h1
    · exfalso
      have hz := congrArg Goldilocks.toZMod h9
      rw [hsDc, h0, hRomBlk] at hz
      simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one,
        Goldilocks.toZMod_zero, gl_toZMod_zero] at hz
    · exact h1
  -- `hasStateMsg = 0` from `hasB2In * hasStateMsg = 0`
  have hst_0 : w 2 5 = 0 := by
    have hz := congrArg Goldilocks.toZMod h7
    rw [hsDc, hb2_1] at hz
    exact (toZMod_eq_zero_iff _).mp (by simpa [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, gl_toZMod_zero] using hz)
  -- `isRomFirst = isFirst`
  have hrf_eq : w 2 14 = w 2 4 := by
    rcases hfirst with hf | hf <;> rcases hrf with hr | hr
    · exact hr.trans hf.symm
    · exfalso
      have hz := congrArg Goldilocks.toZMod h11
      rw [hsDc, hr, hf] at hz
      simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one,
        Goldilocks.toZMod_zero, gl_toZMod_zero] at hz
    · exfalso
      have hz := congrArg Goldilocks.toZMod h12
      rw [hsDc, hRomBlk, hr, hf] at hz
      simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one,
        Goldilocks.toZMod_zero, gl_toZMod_zero] at hz
    · exact hr.trans hf.symm
  have hrom_one : selDChain w * w 2 6 = 1 := by rw [hsDc, hRomBlk]; decide
  have htlo : w 2 0 = fieldOfNat 128 * (w 2 12 + 1) :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hrom_one h15)
  have hf0_last : w 2 1 = w 2 13 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hrom_one h16)
  have hdom0 : w 2 8 = 0 := gl_mul_eq_zero_of_one hrom_one h17
  refine ⟨hb2_1, hst_0, hdom0, hf0, hfirst, hrf_eq, htlo, hf0_last, ?_⟩
  intro hfi
  have hfi_one : selDChain w * w 2 4 = 1 := by rw [hsDc, hfi]; decide
  refine ⟨gl_mul_eq_zero_of_one hfi_one h14, ?_⟩
  intro k
  have hk_lo : selDChain w * w 2 4 *
      (w 0 ⟨2 * k.val, by omega⟩ - fieldOfNat ((blake2bFixedH0Word k).toNat % 2 ^ 32)) =
      Goldilocks.zero := by
    refine hres _ ?_
    unfold dChainResiduals dChainResidualsWith
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, by simp⟩)
  have hk_hi : selDChain w * w 2 4 *
      (w 0 ⟨2 * k.val + 1, by omega⟩ - fieldOfNat ((blake2bFixedH0Word k).toNat / 2 ^ 32)) =
      Goldilocks.zero := by
    refine hres _ ?_
    unfold dChainResiduals dChainResidualsWith
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, by simp⟩)
  exact ⟨gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hfi_one hk_lo),
         gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hfi_one hk_hi)⟩

/-- Helper: extract exact `step < 2^24` from `cpuSharedResiduals w = 0` + 3 `TAG_XOR` bytes. -/
theorem cpuShared_step_sound (w : MacroRow Goldilocks)
    (hSelCpu : selTCore w * (selTSub w ⟨0, by decide⟩ + selTSub w ⟨1, by decide⟩ + selTSub w ⟨2, by decide⟩) = 1)
    (hres : ∀ r ∈ cpuSharedResiduals w, r = Goldilocks.zero)
    (sb0 sb1 sb2 : Nat) (hsb0 : sb0 < 256) (hsb1 : sb1 < 256) (hsb2 : sb2 < 256)
    (hw0 : w 1 12 = Goldilocks.ofNat sb0) (hw1 : w 1 13 = Goldilocks.ofNat sb1)
    (hw2 : w 1 14 = Goldilocks.ofNat sb2) :
    sb0 + 256 * sb1 + 65536 * sb2 < 2 ^ 24 ∧
    w 1 0 = Goldilocks.ofNat (sb0 + 256 * sb1 + 65536 * sb2) := by
  have h0 : w 1 0 = w 1 12 + fieldOfNat 256 * w 1 13 + fieldOfNat 65536 * w 1 14 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hSelCpu (hres _ (by simp [cpuSharedResiduals])))
  refine ⟨by omega, ?_⟩
  apply toZMod_injective
  rw [h0, hw0, hw1, hw2, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
    toZMod_fieldOfNat, toZMod_fieldOfNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
  push_cast; ring

/-- Clean general one-hot extraction over `Goldilocks` (`n ≤ 32`):
Boolean `f k ∈ {0, 1}` with `∑_k f k = 1` implies a unique active index `k0 : Fin n`! -/
theorem gl_oneHot_unique {n : Nat} (hn : n ≤ 32) (f : Fin n → Goldilocks)
    (hbool : ∀ k, f k = 0 ∨ f k = 1) (hsum : ((List.finRange n).map f).sum = 1) :
    ∃ k0 : Fin n, f k0 = 1 ∧ ∀ j : Fin n, j ≠ k0 → f j = 0 := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      ∃ c : Nat, c ≤ l.length ∧
        (l.map f).sum = Goldilocks.ofNat c ∧
        (c = 0 → ∀ x ∈ l, f x = 0) ∧
        (c = 1 → ∃ k0 ∈ l, f k0 = 1 ∧ ∀ j ∈ l, j ≠ k0 → f j = 0) := by
    intro l hnd
    induction l with
    | nil =>
      refine ⟨0, Nat.le_refl 0, ?_, fun _ _ hx => absurd hx List.not_mem_nil, fun h => absurd h (by decide)⟩
      apply toZMod_injective
      rw [List.map_nil, List.sum_nil, toZMod_ofNat, Nat.cast_zero, Goldilocks.toZMod_zero]
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨c, hcle, hsum_tl, hc0, hc1⟩ := ih hnd.2
      rcases hbool a with h0 | h1
      · refine ⟨c, by simp; omega, ?_, ?_, ?_⟩
        · rw [List.map_cons, List.sum_cons, h0, hsum_tl]
          apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add]
        · intro hc x hx
          rcases List.mem_cons.mp hx with rfl | hxtl
          · exact h0
          · exact hc0 hc x hxtl
        · intro hc
          obtain ⟨k0, hk0_mem, hk0_eq, hrest⟩ := hc1 hc
          refine ⟨k0, List.mem_cons_of_mem _ hk0_mem, hk0_eq, fun j hj hne => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hjtl
          · exact h0
          · exact hrest j hjtl hne
      · refine ⟨c + 1, by simp; omega, ?_, fun h => absurd h (by omega), ?_⟩
        · rw [List.map_cons, List.sum_cons, h1, hsum_tl]
          apply toZMod_injective
          rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat, Nat.cast_add, Nat.cast_one]
          ring
        · intro hc
          have hc_zero : c = 0 := by omega
          refine ⟨a, List.mem_cons_self, h1, fun j hj hne => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hjtl
          · exact absurd rfl hne
          · exact hc0 hc_zero j hjtl
  obtain ⟨c, hcle, hsum_c, _, hc1⟩ := haux (List.finRange n) (List.nodup_finRange n)
  rw [List.length_finRange] at hcle
  have hp : 32 < Goldilocks.order := by unfold Goldilocks.order; omega
  have h1eq : (1 : Goldilocks) = Goldilocks.ofNat 1 := by
    apply toZMod_injective; rw [Goldilocks.toZMod_one, toZMod_ofNat, Nat.cast_one]
  have hc_eq1 : c = 1 :=
    gl_ofNat_inj_of_lt (by omega) (by omega) (hsum_c.symm.trans (hsum.trans h1eq))
  obtain ⟨k0, _, hk0_eq, hrest⟩ := hc1 hc_eq1
  exact ⟨k0, hk0_eq, fun j hj => hrest j (List.mem_finRange j) hj⟩

/-- Sister lemma to `gl_oneHot_unique` for at-most-one-hot Boolean selectors (`∑ f ∈ {0, 1}`):
if `∑_k f k = 0` then EVERY `f k = 0`; if `∑_k f k = 1` then a UNIQUE `k0` has `f k0 = 1`. -/
theorem gl_bool_sum_zero {n : Nat} (hn : n ≤ 32) (f : Fin n → Goldilocks)
    (hbool : ∀ k, f k = 0 ∨ f k = 1) (hsum : ((List.finRange n).map f).sum = 0) :
    ∀ k : Fin n, f k = 0 := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      ∃ c : Nat, c ≤ l.length ∧
        (l.map f).sum = Goldilocks.ofNat c ∧
        (c = 0 → ∀ x ∈ l, f x = 0) := by
    intro l hnd
    induction l with
    | nil =>
      refine ⟨0, Nat.le_refl 0, ?_, fun _ _ hx => absurd hx List.not_mem_nil⟩
      apply toZMod_injective
      rw [List.map_nil, List.sum_nil, toZMod_ofNat, Nat.cast_zero, Goldilocks.toZMod_zero]
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨c, hcle, hsum_tl, hc0⟩ := ih hnd.2
      rcases hbool a with h0 | h1
      · refine ⟨c, by simp; omega, ?_, ?_⟩
        · rw [List.map_cons, List.sum_cons, h0, hsum_tl]
          apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add]
        · intro hc x hx
          rcases List.mem_cons.mp hx with rfl | hxtl
          · exact h0
          · exact hc0 hc x hxtl
      · refine ⟨c + 1, by simp; omega, ?_, fun h => absurd h (by omega)⟩
        rw [List.map_cons, List.sum_cons, h1, hsum_tl]
        apply toZMod_injective
        rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat, Nat.cast_add, Nat.cast_one]
        ring
  obtain ⟨c, hcle, hsum_c, hc0⟩ := haux (List.finRange n) (List.nodup_finRange n)
  rw [List.length_finRange] at hcle
  have hp : 32 < Goldilocks.order := by unfold Goldilocks.order; omega
  have h0eq : (0 : Goldilocks) = Goldilocks.ofNat 0 := by
    apply toZMod_injective; rw [Goldilocks.toZMod_zero, toZMod_ofNat, Nat.cast_zero]
  have hc_eq0 : c = 0 :=
    gl_ofNat_inj_of_lt (by omega) (by omega) (hsum_c.symm.trans (hsum.trans h0eq))
  exact fun k => hc0 hc_eq0 k (List.mem_finRange k)

private theorem gl_sum_fin4 (f : Fin 4 → Goldilocks) :
    ((List.finRange 4).map f).sum = f 0 + f 1 + f 2 + f 3 := by
  rw [show List.finRange 4 = [0, 1, 2, 3] from rfl]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  apply toZMod_injective
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; ring

private theorem gl_sum_fin5 (f : Fin 5 → Goldilocks) :
    ((List.finRange 5).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show List.finRange 5 = [0, 1, 2, 3, 4] from rfl]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  apply toZMod_injective
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; ring

private theorem gl_sum_fin8 (f : Fin 8 → Goldilocks) :
    ((List.finRange 8).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  apply toZMod_injective
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; ring

private theorem gl_sum_fin10 (f : Fin 10 → Goldilocks) :
    ((List.finRange 10).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [show List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  apply toZMod_injective
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; ring

private theorem fp5_neg_one_mul_add {R : Type} [CommRing R] (x y : R) :
    (-1 : R) * x + y = y - x := by ring

private theorem fp5_add_comm_ring {R : Type} [CommRing R] (x y : R) :
    x + y = y + x := add_comm x y

/-- **`s_CpuAlu` (`op = 0..9`) Exact Micro-VM Step Soundness:**
Whenever `selCpuAlu w = 1`, `cpuAluResiduals w = 0`, and `step < 2^24`, the transition
`(curState → nextState)` matches `vmStep` for the exact opcode `op ∈ 0..9` (in particular,
`op = 9 HALT_ACCEPT` forces `r0 = 1`, `pcNext = 0xFFFF`, `stepNext = 0`, `rNext = 0`, `eNext = 0`)! -/
theorem sCpuAlu_row_sound (w : MacroRow Goldilocks) (hsAlu : selCpuAlu w = 1)
    (hres : ∀ r ∈ cpuAluResiduals w, r = Goldilocks.zero)
    (step pc : Nat) (hstep_lt : step < 2 ^ 24) (_hpc_lt : pc < pcHaltSentinel)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwPc : w 1 1 = Goldilocks.ofNat pc)
    (a1 a2 : Nat) (ha1_lt : a1 < 256) (ha2_lt : a2 < 256)
    (hwA1 : w 1 17 = Goldilocks.ofNat a1) (hwA2 : w 1 18 = Goldilocks.ofNat a2)
    (hjmp_bool : w 0 16 = 1 → a1 < 2 ∧ a2 < 2)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5)
    (packTable : Nat → UInt64 × UInt64) (b2Table : Nat → Digest64) :
    ∃ (op a0 : Nat), op < 10 ∧ a0 < 4 ∧
      w 1 15 = Goldilocks.ofNat op ∧ w 1 16 = Goldilocks.ofNat a0 ∧
      let stCur : VmState :=
        { step, pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
      let ins : VmInstr := { op, a0, a1, a2, imm := w 1 19 }
      let tape : VmTape :=
        { witScalar := fun _ => w 1 7
          witExt5 := fun _ => ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩
          packTable, b2Table }
      (op = 9 ∧ w 1 2 = 1 ∧ w 1 6 = fieldOfNat pcHaltSentinel ∧ w 1 11 = 0 ∧
        w 1 7 = 0 ∧ w 1 8 = 0 ∧ w 1 9 = 0 ∧ w 1 10 = 0 ∧
        w 0 5 = 0 ∧ w 0 6 = 0 ∧ w 0 7 = 0 ∧ w 0 8 = 0 ∧ w 0 9 = 0 ∧
        vmStep pubIo memSize tape ins stCur = some (Sum.inl true)) ∨
      (op < 9 ∧ w 1 11 = Goldilocks.ofNat (step + 1) ∧
        ∃ stNext : VmState,
          vmStep pubIo memSize tape ins stCur = some (Sum.inr stNext) ∧
          stNext.step = step + 1 ∧
          w 1 6 = Goldilocks.ofNat stNext.pc ∧
          w 1 7 = stNext.r0 ∧ w 1 8 = stNext.r1 ∧ w 1 9 = stNext.r2 ∧ w 1 10 = stNext.r3 ∧
          stNext.e = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ ∧
          stNext.mem = mem) := by
  have hmemAlu : ∀ x ∈ cpuAluResiduals w, x = Goldilocks.zero := hres
  let aluOh : Fin 10 → Goldilocks := fun k => w 0 ⟨10 + k.val, by omega⟩
  let oh : Fin 4 → Goldilocks := fun k => w 2 ⟨k.val, by omega⟩
  -- Note `cpuAluResiduals` is left-associative (matching `gadgets.rs:722-814`):
  -- `((((((((((aluOhBools ++ aluOpAux) ++ ohRes) ++ ohAux) ++ keepRRes) ++ keepERes) ++ transPreMov) ++ movRes) ++ transPostMov) ++ haltRRes) ++ haltERes)`
  have haluBool : ∀ k : Fin 10, aluOh k = 0 ∨ aluOh k = 1 := fun k => by
    have h0 : selCpuAlu w * aluOh k * (aluOh k - 1) = Goldilocks.zero := by
      refine hmemAlu _ ?_; unfold cpuAluResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))))))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsAlu (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hohBool : ∀ k : Fin 4, oh k = 0 ∨ oh k = 1 := fun k => by
    have h0 : selCpuAlu w * oh k * (oh k - 1) = Goldilocks.zero := by
      refine hmemAlu _ ?_; unfold cpuAluResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, by simp [oh]⟩)))))))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsAlu (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have haux : ∀ i (hi : i < 12),
      let aluOhSum := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 3 + aluOh 4 +
        aluOh 5 + aluOh 6 + aluOh 7 + aluOh 8 + aluOh 9
      let aluOpVal := aluOh 1 + fieldOfNat 2 * aluOh 2 + fieldOfNat 3 * aluOh 3 +
        fieldOfNat 4 * aluOh 4 + fieldOfNat 5 * aluOh 5 + fieldOfNat 6 * aluOh 6 +
        fieldOfNat 7 * aluOh 7 + fieldOfNat 8 * aluOh 8 + fieldOfNat 9 * aluOh 9
      ([ selCpuAlu w * (aluOhSum - 1),
         selCpuAlu w * (w 1 15 - aluOpVal),
         selCpuAlu w * (oh 0 + oh 1 + oh 2 + oh 3 - 1),
         selCpuAlu w * (w 1 16 - (oh 1 + fieldOfNat 2 * oh 2 + fieldOfNat 3 * oh 3)),
         selCpuAlu w * w 2 5 * (w 2 5 - 1),
         selCpuAlu w * w 2 5 * (w 1 2 - w 2 4),
         selCpuAlu w * (((1 : Goldilocks) - w 2 5) - (w 1 2 - w 2 4) * w 2 6),
         selCpuAlu w * (w 2 7 - (w 2 5 * w 1 19 + ((1 : Goldilocks) - w 2 5) * (w 1 1 + 1))),
         selCpuAlu w * (w 2 8 - w 1 2 * w 2 4),
         selCpuAlu w * (w 2 9 - (w 1 17 * w 1 2 + w 1 18 * w 2 4 + w 1 19)),
         selCpuAlu w * (w 2 10 - (((1 : Goldilocks) - w 1 18) * w 1 19 + w 1 18 * w 1 5)),
         selCpuAlu w * (w 2 11 - (((1 : Goldilocks) - w 1 17) * w 1 5 + w 1 17 * (w 1 1 + 1))) ][i]'hi) =
        Goldilocks.zero := fun i hi => by
    refine hmemAlu _ ?_; unfold cpuAluResiduals
    let aluOhSum := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 3 + aluOh 4 +
      aluOh 5 + aluOh 6 + aluOh 7 + aluOh 8 + aluOh 9
    let aluOpVal := aluOh 1 + fieldOfNat 2 * aluOh 2 + fieldOfNat 3 * aluOh 3 +
      fieldOfNat 4 * aluOh 4 + fieldOfNat 5 * aluOh 5 + fieldOfNat 6 * aluOh 6 +
      fieldOfNat 7 * aluOh 7 + fieldOfNat 8 * aluOh 8 + fieldOfNat 9 * aluOh 9
    have hm : _ ∈
        [ selCpuAlu w * (aluOhSum - 1),
          selCpuAlu w * (w 1 15 - aluOpVal) ] ++
        [ selCpuAlu w * (oh 0 + oh 1 + oh 2 + oh 3 - 1),
          selCpuAlu w * (w 1 16 - (oh 1 + fieldOfNat 2 * oh 2 + fieldOfNat 3 * oh 3)),
          selCpuAlu w * w 2 5 * (w 2 5 - 1),
          selCpuAlu w * w 2 5 * (w 1 2 - w 2 4),
          selCpuAlu w * (((1 : Goldilocks) - w 2 5) - (w 1 2 - w 2 4) * w 2 6),
          selCpuAlu w * (w 2 7 - (w 2 5 * w 1 19 + ((1 : Goldilocks) - w 2 5) * (w 1 1 + 1))),
          selCpuAlu w * (w 2 8 - w 1 2 * w 2 4),
          selCpuAlu w * (w 2 9 - (w 1 17 * w 1 2 + w 1 18 * w 2 4 + w 1 19)),
          selCpuAlu w * (w 2 10 - (((1 : Goldilocks) - w 1 18) * w 1 19 + w 1 18 * w 1 5)),
          selCpuAlu w * (w 2 11 - (((1 : Goldilocks) - w 1 17) * w 1 5 + w 1 17 * (w 1 1 + 1))) ] :=
      List.getElem_mem hi
    rcases List.mem_append.mp hm with h1 | h2
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ h1)))))))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ h2)))))))
  -- Obtain unique `op : Fin 10` and `a0 : Fin 4`!
  have haluSum : ((List.finRange 10).map aluOh).sum = 1 := by
    rw [gl_sum_fin10]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 0 (by decide)))
  obtain ⟨opF, hop1, hop0⟩ := gl_oneHot_unique (by decide) aluOh haluBool haluSum
  have hohSum : ((List.finRange 4).map oh).sum = 1 := by
    rw [gl_sum_fin4]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 2 (by decide)))
  obtain ⟨a0F, ha01, ha00⟩ := gl_oneHot_unique (by decide) oh hohBool hohSum
  have hop_eval : ∀ k : Fin 10, aluOh k = if k = opF then 1 else 0 := fun k => by
    by_cases h : k = opF
    · subst h; simp [hop1]
    · simp [h, hop0 k h]
  have hoh_eval : ∀ k : Fin 4, oh k = if k = a0F then 1 else 0 := fun k => by
    by_cases h : k = a0F
    · subst h; simp [ha01]
    · simp [h, ha00 k h]
  -- `w 1 15 = ofNat opF.val`, `w 1 16 = ofNat a0F.val`, `vSel = w 2 4 = r[a0F]`
  have hwOp : w 1 15 = Goldilocks.ofNat opF.val := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 1 (by decide)))
    rw [h0, hop_eval 1, hop_eval 2, hop_eval 3, hop_eval 4, hop_eval 5,
      hop_eval 6, hop_eval 7, hop_eval 8, hop_eval 9]
    fin_cases opF <;> decide
  have hwA0 : w 1 16 = Goldilocks.ofNat a0F.val := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 3 (by decide)))
    rw [h0, hoh_eval 1, hoh_eval 2, hoh_eval 3]
    fin_cases a0F <;> decide
  have hvSel : w 2 4 = w 1 ⟨2 + a0F.val, by omega⟩ := by
    have h0 : selCpuAlu w * oh a0F * (w 2 4 - w 1 ⟨2 + a0F.val, by omega⟩) = Goldilocks.zero := by
      refine hmemAlu _ ?_; unfold cpuAluResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a0F, List.mem_finRange a0F, by simp [oh]⟩)))))))))
    have h1 : selCpuAlu w * oh a0F = 1 := by rw [hsAlu, ha01]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 h0)
  have hmovR : ∀ k : Fin 4, w 2 ⟨12 + k.val, by omega⟩ =
      if k = a0F then w 1 2 else w 1 ⟨2 + k.val, by omega⟩ := fun k => by
    have h0 : selCpuAlu w * (w 2 ⟨12 + k.val, by omega⟩ -
        (oh k * w 1 2 + ((1 : Goldilocks) - oh k) * w 1 ⟨2 + k.val, by omega⟩)) =
        Goldilocks.zero := by
      refine hmemAlu _ ?_; unfold cpuAluResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, by simp [oh]⟩)))))))))
    have h1 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu h0)
    by_cases hk : k = a0F
    · subst hk; simp only [↓reduceIte]; apply toZMod_injective
      rw [h1, ha01]; simp [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_one]
    · simp only [hk, ↓reduceIte]; apply toZMod_injective
      rw [h1, ha00 k hk]; simp [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]
  -- Equality flag `eqF = w 2 5 = (if r0 == vSel then 1 else 0)`
  have heqF : w 2 5 = if w 1 2 == w 2 4 then 1 else 0 := by
    have hbool : w 2 5 = 0 ∨ w 2 5 = 1 :=
      gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsAlu (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod (haux 4 (by decide))
        simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
    have hzero := haux 5 (by decide)
    have hinv := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 6 (by decide)))
    by_cases he : w 1 2 = w 2 4
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      rcases hbool with hf0 | hf1
      · exfalso
        have hz := congrArg Goldilocks.toZMod hinv
        rw [hf0, he, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_zero, Goldilocks.toZMod_mul,
          Goldilocks.toZMod_sub, sub_self, zero_mul] at hz
        exact one_ne_zero hz
      · exact hf1
    · have hbeq : (w 1 2 == w 2 4) = false := beq_false_of_ne he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rcases hbool with hf0 | hf1
      · exact hf0
      · exfalso
        have h1 : selCpuAlu w * w 2 5 = 1 := by rw [hsAlu, hf1]; decide
        exact he (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 hzero))
  have hwBpc : w 2 7 = if w 1 2 == w 2 4 then w 1 19 else w 1 1 + 1 := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 7 (by decide)))
    rw [heqF] at h0
    by_cases he : w 1 2 == w 2 4
    · simp only [he, ↓reduceIte] at h0 ⊢
      exact toZMod_injective (by rw [h0]; simp [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_one])
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
      exact toZMod_injective (by rw [h0]; simp [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
  have hprod : w 2 8 = w 1 2 * w 2 4 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 8 (by decide)))
  have hlin : w 2 9 = w 1 17 * w 1 2 + w 1 18 * w 2 4 + w 1 19 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 9 (by decide)))
  have hjmpTgt : w 2 10 = ((1 : Goldilocks) - w 1 18) * w 1 19 + w 1 18 * w 1 5 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 10 (by decide)))
  have hr3Jmp : w 2 11 = ((1 : Goldilocks) - w 1 17) * w 1 5 + w 1 17 * (w 1 1 + 1) :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 11 (by decide)))
  -- Extract transition equations from `cpuAluResiduals` (`keepRRes`, `transPreMov`, `transPostMov`)
  have htrans : ∀ (i : Nat) (hi : i < 16),
      let keepR0 := aluOh 4 + aluOh 5 + aluOh 6 + aluOh 8
      let keepR12 := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 6 + aluOh 7 + aluOh 8
      let keepR3 := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 7 + aluOh 8
      let pcInc := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 3 + aluOh 7 + aluOh 8
      ([ selCpuAlu w * keepR0 * (w 1 7 - w 1 2),
         selCpuAlu w * keepR12 * (w 1 8 - w 1 3),
         selCpuAlu w * keepR12 * (w 1 9 - w 1 4),
         selCpuAlu w * keepR3 * (w 1 10 - w 1 5),
         selCpuAlu w * pcInc * (w 1 6 - (w 1 1 + 1)),
         selCpuAlu w * ((1 : Goldilocks) - aluOh 9) * (w 1 11 - (w 1 0 + 1)),
         selCpuAlu w * aluOh 0 * (w 1 7 - w 2 9),
         selCpuAlu w * aluOh 1 * (w 1 7 - (w 1 2 - w 2 4 + w 1 19)),
         selCpuAlu w * aluOh 2 * (w 1 7 - (w 2 8 + w 1 19)),
         selCpuAlu w * aluOh 4 * (w 1 6 - w 2 7),
         selCpuAlu w * aluOh 5 * (w 1 6 - (w 1 19 + w 1 1 + 1 - w 2 7)),
         selCpuAlu w * aluOh 6 * (w 1 6 - w 2 10),
         selCpuAlu w * aluOh 6 * (w 1 10 - w 2 11),
         selCpuAlu w * aluOh 9 * (w 1 2 - 1),
         selCpuAlu w * aluOh 9 * (w 1 6 - fieldOfNat pcHaltSentinel),
         selCpuAlu w * aluOh 9 * w 1 11 ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hmemAlu _ ?_; unfold cpuAluResiduals
    let keepR0 := aluOh 4 + aluOh 5 + aluOh 6 + aluOh 8
    let keepR12 := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 6 + aluOh 7 + aluOh 8
    let keepR3 := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 7 + aluOh 8
    let pcInc := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 3 + aluOh 7 + aluOh 8
    have hm : _ ∈
        ([ selCpuAlu w * keepR0 * (w 1 7 - w 1 2),
           selCpuAlu w * keepR12 * (w 1 8 - w 1 3),
           selCpuAlu w * keepR12 * (w 1 9 - w 1 4),
           selCpuAlu w * keepR3 * (w 1 10 - w 1 5) ] ++
         [ selCpuAlu w * pcInc * (w 1 6 - (w 1 1 + 1)),
           selCpuAlu w * ((1 : Goldilocks) - aluOh 9) * (w 1 11 - (w 1 0 + 1)),
           selCpuAlu w * aluOh 0 * (w 1 7 - w 2 9),
           selCpuAlu w * aluOh 1 * (w 1 7 - (w 1 2 - w 2 4 + w 1 19)),
           selCpuAlu w * aluOh 2 * (w 1 7 - (w 2 8 + w 1 19)) ]) ++
        [ selCpuAlu w * aluOh 4 * (w 1 6 - w 2 7),
          selCpuAlu w * aluOh 5 * (w 1 6 - (w 1 19 + w 1 1 + 1 - w 2 7)),
          selCpuAlu w * aluOh 6 * (w 1 6 - w 2 10),
          selCpuAlu w * aluOh 6 * (w 1 10 - w 2 11),
          selCpuAlu w * aluOh 9 * (w 1 2 - 1),
          selCpuAlu w * aluOh 9 * (w 1 6 - fieldOfNat pcHaltSentinel),
          selCpuAlu w * aluOh 9 * w 1 11 ] :=
      List.getElem_mem hi
    rcases List.mem_append.mp hm with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ h1))))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ h2))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h3))
  -- Pre-prove all subset-selector `= 1` facts ONCE before `fin_cases opF`!
  have hsel_r0 : opF.val ∈ [4, 5, 6, 8] →
      selCpuAlu w * (aluOh 4 + aluOh 5 + aluOh 6 + aluOh 8) = 1 := fun hm => by
    rw [hsAlu, hop_eval 4, hop_eval 5, hop_eval 6, hop_eval 8]
    fin_cases opF <;> simp at hm <;> decide
  have hsel_r12 : opF.val ∈ [0, 1, 2, 4, 5, 6, 7, 8] →
      selCpuAlu w * (aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 6 + aluOh 7 + aluOh 8) = 1 := fun hm => by
    rw [hsAlu, hop_eval 0, hop_eval 1, hop_eval 2, hop_eval 4, hop_eval 5, hop_eval 6, hop_eval 7, hop_eval 8]
    fin_cases opF <;> simp at hm <;> decide
  have hsel_r3 : opF.val ∈ [0, 1, 2, 4, 5, 7, 8] →
      selCpuAlu w * (aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 7 + aluOh 8) = 1 := fun hm => by
    rw [hsAlu, hop_eval 0, hop_eval 1, hop_eval 2, hop_eval 4, hop_eval 5, hop_eval 7, hop_eval 8]
    fin_cases opF <;> simp at hm <;> decide
  have hsel_pc : opF.val ∈ [0, 1, 2, 3, 7, 8] →
      selCpuAlu w * (aluOh 0 + aluOh 1 + aluOh 2 + aluOh 3 + aluOh 7 + aluOh 8) = 1 := fun hm => by
    rw [hsAlu, hop_eval 0, hop_eval 1, hop_eval 2, hop_eval 3, hop_eval 7, hop_eval 8]
    fin_cases opF <;> simp at hm <;> decide
  have hsel_one : selCpuAlu w * aluOh opF = 1 := by rw [hsAlu, hop1]; decide
  have hExt5_mk : ∀ {a b : GoldilocksExt5},
      a.c0 = b.c0 → a.c1 = b.c1 → a.c2 = b.c2 → a.c3 = b.c3 → a.c4 = b.c4 → a = b := by
    intro a b h0 h1 h2 h3 h4; cases a; cases b; congr
  have hkeepE : opF.val ≠ 8 → opF.val ≠ 9 →
      (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) =
      ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ := fun hne8 hne9 => by
    have hkE : ∀ k : Fin 5, w 0 ⟨5 + k.val, by omega⟩ = w 0 ⟨k.val, by omega⟩ := fun k => by
      have h0 : selCpuAlu w * ((1 : Goldilocks) - aluOh 8 - aluOh 9) *
          (w 0 ⟨5 + k.val, by omega⟩ - w 0 ⟨k.val, by omega⟩) = Goldilocks.zero := by
        refine hmemAlu _ ?_; unfold cpuAluResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))))
      have h8z : aluOh 8 = 0 := hop0 ⟨8, by decide⟩ (fun h => hne8 (congrArg Fin.val h).symm)
      have h9z : aluOh 9 = 0 := hop0 ⟨9, by decide⟩ (fun h => hne9 (congrArg Fin.val h).symm)
      have h1 : selCpuAlu w * ((1 : Goldilocks) - aluOh 8 - aluOh 9) = 1 := by rw [hsAlu, h8z, h9z]; decide
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 h0)
    exact hExt5_mk (hkE 0).symm (hkE 1).symm (hkE 2).symm (hkE 3).symm (hkE 4).symm
  have hstepInc : opF.val ≠ 9 → w 1 11 = Goldilocks.ofNat (step + 1) := fun hne9 => by
    have h9z : aluOh 9 = 0 := hop0 ⟨9, by decide⟩ (fun h => hne9 (congrArg Fin.val h).symm)
    have h1 : selCpuAlu w * ((1 : Goldilocks) - aluOh 9) = 1 := by rw [hsAlu, h9z]; decide
    have heq := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (htrans 5 (by decide)))
    apply toZMod_injective
    rw [heq, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]
    push_cast; rfl
  have hpcPlus1 : w 1 1 + 1 = Goldilocks.ofNat (pc + 1) := by
    apply toZMod_injective
    rw [hwPc, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hgetReg :
      ({ step, pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
         e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem } : VmState).getReg a0F.val = w 2 4 := by
    rw [hvSel]; fin_cases a0F <;> rfl
  refine ⟨opF.val, a0F.val, opF.isLt, a0F.isLt, hwOp, hwA0, ?_⟩
  -- Dispatch cleanly on the 10 opcodes `opF : Fin 10` (explicit `stNext` in every branch!)
  fin_cases opF
  · -- `op = 0`: `OP_ADD_LIN`
    right
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_pc := hsel_pc (by decide)
    have h1_0 : selCpuAlu w * aluOh 0 = 1 := hsel_one
    have hr0' : w 1 7 = ((Goldilocks.ofNat a1).mul (w 1 2)).add (((Goldilocks.ofNat a2).mul (w 2 4)).add (w 1 19)) := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_0 (htrans 6 (by decide)))
      apply toZMod_injective
      rw [h, hlin, hwA1, hwA2, gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul,
        Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul]; ring
    let stN : VmState :=
      { step := step + 1, pc := pc + 1, r0 := w 1 7, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
    refine ⟨by decide, hstepInc (by decide), stN,
      ?_, rfl,
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_pc (htrans 4 (by decide)))).trans hpcPlus1,
      rfl,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      hkeepE (by decide) (by decide), rfl⟩
    dsimp only [stN]; unfold vmStep
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hstep_lt))]
    simp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr a0F.isLt)), hgetReg, hr0']
  · -- `op = 1`: `OP_SUB`
    right
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_pc := hsel_pc (by decide)
    have h1_1 : selCpuAlu w * aluOh 1 = 1 := hsel_one
    have hr0' : w 1 7 = ((w 1 2).sub (w 2 4)).add (w 1 19) := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_1 (htrans 7 (by decide)))
      apply toZMod_injective
      rw [h, gl_toZMod_add, gl_toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_sub]
    let stN : VmState :=
      { step := step + 1, pc := pc + 1, r0 := w 1 7, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
    refine ⟨by decide, hstepInc (by decide), stN,
      ?_, rfl,
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_pc (htrans 4 (by decide)))).trans hpcPlus1,
      rfl,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      hkeepE (by decide) (by decide), rfl⟩
    dsimp only [stN]; unfold vmStep
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hstep_lt))]
    simp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr a0F.isLt)), hgetReg, hr0']
  · -- `op = 2`: `OP_MUL`
    right
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_pc := hsel_pc (by decide)
    have h1_2 : selCpuAlu w * aluOh 2 = 1 := hsel_one
    have hr0' : w 1 7 = ((w 1 2).mul (w 2 4)).add (w 1 19) := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_2 (htrans 8 (by decide)))
      rw [hprod] at h
      apply toZMod_injective
      rw [h, gl_toZMod_add, gl_toZMod_mul, Goldilocks.toZMod_add, Goldilocks.toZMod_mul]
    let stN : VmState :=
      { step := step + 1, pc := pc + 1, r0 := w 1 7, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
    refine ⟨by decide, hstepInc (by decide), stN,
      ?_, rfl,
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_pc (htrans 4 (by decide)))).trans hpcPlus1,
      rfl,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      hkeepE (by decide) (by decide), rfl⟩
    dsimp only [stN]; unfold vmStep
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hstep_lt))]
    simp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr a0F.isLt)), hgetReg, hr0']
  · -- `op = 3`: `OP_MOV_FROM_R0`
    right
    have h1_pc := hsel_pc (by decide)
    have h1_3 : selCpuAlu w * aluOh 3 = 1 := hsel_one
    have hmov : ∀ k : Fin 4, w 1 ⟨7 + k.val, by omega⟩ = w 2 ⟨12 + k.val, by omega⟩ := fun k => by
      have h0 : selCpuAlu w * aluOh 3 * (w 1 ⟨7 + k.val, by omega⟩ - w 2 ⟨12 + k.val, by omega⟩) = Goldilocks.zero := by
        refine hmemAlu _ ?_; unfold cpuAluResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_3 h0)
    have h0 := (hmov 0).trans (hmovR 0); have h1 := (hmov 1).trans (hmovR 1)
    have h2 := (hmov 2).trans (hmovR 2); have h3 := (hmov 3).trans (hmovR 3)
    let stM : VmState :=
      ({ step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
         e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem } : VmState).setReg a0F.val (w 1 2)
    refine ⟨by decide, hstepInc (by decide), stM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr a0F.isLt, stM]
    · fin_cases a0F <;> rfl
    · have hp := (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_pc (htrans 4 (by decide)))).trans hpcPlus1
      fin_cases a0F <;> simpa [stM, VmState.setReg] using hp
    · fin_cases a0F <;> simpa [stM, VmState.setReg] using h0
    · fin_cases a0F <;> simpa [stM, VmState.setReg] using h1
    · fin_cases a0F <;> simpa [stM, VmState.setReg] using h2
    · fin_cases a0F <;> simpa [stM, VmState.setReg] using h3
    · have he := hkeepE (by decide) (by decide)
      fin_cases a0F <;> simpa [stM, VmState.setReg] using he
    · fin_cases a0F <;> rfl
  · -- `op = 4`: `OP_BEQ`
    right
    have h1_r0 := hsel_r0 (by decide)
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_4 : selCpuAlu w * aluOh 4 = 1 := hsel_one
    have hpc' : w 1 6 = Goldilocks.ofNat (if w 1 2 == w 2 4 then (w 1 19).toNat else pc + 1) := by
      have h := (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_4 (htrans 9 (by decide)))).trans hwBpc
      by_cases he : w 1 2 == w 2 4
      · simp only [he, ↓reduceIte] at h ⊢
        rw [h]; apply toZMod_injective; rw [toZMod_ofNat, gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact h.trans hpcPlus1
    refine ⟨by decide, hstepInc (by decide),
      { step := step + 1, pc := if w 1 2 == w 2 4 then (w 1 19).toNat else pc + 1,
        r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem },
      ?_, rfl, hpc',
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r0 (htrans 0 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      hkeepE (by decide) (by decide), rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr a0F.isLt, hgetReg]
  · -- `op = 5`: `OP_BNE`
    right
    have h1_r0 := hsel_r0 (by decide)
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_5 : selCpuAlu w * aluOh 5 = 1 := hsel_one
    have hpc' : w 1 6 = Goldilocks.ofNat (if w 1 2 != w 2 4 then (w 1 19).toNat else pc + 1) := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_5 (htrans 10 (by decide)))
      rw [hwBpc] at h
      by_cases he : w 1 2 == w 2 4
      · have hne : (w 1 2 != w 2 4) = false := by simp [bne, he]
        simp only [he, hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        apply toZMod_injective
        rw [h, ← hpcPlus1, Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_add,
          Goldilocks.toZMod_add]
        ring
      · have hne : (w 1 2 != w 2 4) = true := by simp [bne, he]
        simp only [he, hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        apply toZMod_injective
        rw [h, toZMod_ofNat, gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val,
          Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_add]
        ring
    refine ⟨by decide, hstepInc (by decide),
      { step := step + 1, pc := if w 1 2 != w 2 4 then (w 1 19).toNat else pc + 1,
        r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem },
      ?_, rfl, hpc',
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r0 (htrans 0 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      hkeepE (by decide) (by decide), rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr a0F.isLt, hgetReg]
  · -- `op = 6`: `OP_JMP_JAL_JR`
    right
    obtain ⟨ha1_2, ha2_2⟩ := hjmp_bool hop1
    have h1_r0 := hsel_r0 (by decide)
    have h1_r12 := hsel_r12 (by decide)
    have h1_6 : selCpuAlu w * aluOh 6 = 1 := hsel_one
    have hpc' : w 1 6 = Goldilocks.ofNat (if a2 == 1 then (w 1 5).toNat else (w 1 19).toNat) := by
      have h := (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_6 (htrans 11 (by decide)))).trans hjmpTgt
      have ha2_c : a2 = 0 ∨ a2 = 1 := by omega
      have h01 : ((0 : Nat) == 1) = false := rfl
      rcases ha2_c with rfl | rfl
      · simp only [h01, Bool.false_eq_true, ↓reduceIte]
        apply toZMod_injective
        rw [h, hwA2, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
          Goldilocks.toZMod_one, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat,
          gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
        push_cast; ring
      · simp only [beq_self_eq_true, ↓reduceIte]
        apply toZMod_injective
        rw [h, hwA2, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
          Goldilocks.toZMod_one, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat,
          gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
        push_cast; ring
    have hr3' : w 1 10 = if a1 == 1 then Goldilocks.ofNat (pc + 1) else w 1 5 := by
      have h := (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_6 (htrans 12 (by decide)))).trans hr3Jmp
      have ha1_c : a1 = 0 ∨ a1 = 1 := by omega
      have h01 : ((0 : Nat) == 1) = false := rfl
      rcases ha1_c with rfl | rfl
      · simp only [h01, Bool.false_eq_true, ↓reduceIte]
        apply toZMod_injective
        rw [h, hwA1, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
          Goldilocks.toZMod_one, Goldilocks.toZMod_mul, toZMod_ofNat]
        push_cast; ring
      · simp only [beq_self_eq_true, ↓reduceIte]
        apply toZMod_injective
        rw [h, hwA1, hpcPlus1, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
          Goldilocks.toZMod_one, Goldilocks.toZMod_mul, toZMod_ofNat]
        push_cast; ring
    refine ⟨by decide, hstepInc (by decide),
      { step := step + 1, pc := if a2 == 1 then (w 1 5).toNat else (w 1 19).toNat,
        r0 := w 1 2, r1 := w 1 3, r2 := w 1 4,
        r3 := if a1 == 1 then Goldilocks.ofNat (pc + 1) else w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem },
      ?_, rfl, hpc',
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r0 (htrans 0 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      hr3', hkeepE (by decide) (by decide), rfl⟩
    have hg : (decide (a0F.val ≥ 4) || decide (a1 ≥ 2) || decide (a2 ≥ 2)) = false := by
      have := a0F.isLt; simp [not_le.mpr this, not_le.mpr ha1_2, not_le.mpr ha2_2]
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hg, Bool.false_eq_true]
  · -- `op = 7`: `OP_READ_WIT_SCALAR`
    right
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_pc := hsel_pc (by decide)
    refine ⟨by decide, hstepInc (by decide),
      { step := step + 1, pc := pc + 1,
        r0 := w 1 7, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem },
      ?_, rfl,
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_pc (htrans 4 (by decide)))).trans hpcPlus1,
      rfl,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      hkeepE (by decide) (by decide), rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr a0F.isLt]
  · -- `op = 8`: `OP_READ_WIT_EXT5`
    right
    have h1_r0 := hsel_r0 (by decide)
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_pc := hsel_pc (by decide)
    refine ⟨by decide, hstepInc (by decide),
      { step := step + 1, pc := pc + 1,
        r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩, mem },
      ?_, rfl,
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_pc (htrans 4 (by decide)))).trans hpcPlus1,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r0 (htrans 0 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      rfl, rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr a0F.isLt]
  · -- `op = 9`: `OP_HALT_ACCEPT`
    left
    have h1_9 : selCpuAlu w * aluOh 9 = 1 := hsel_one
    have hr0_1 : w 1 2 = 1 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_9 (htrans 13 (by decide)))
    have hpc_h : w 1 6 = fieldOfNat pcHaltSentinel :=
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_9 (htrans 14 (by decide)))
    have hst_0 : w 1 11 = 0 := gl_mul_eq_zero_of_one h1_9 (htrans 15 (by decide))
    have hrn_0 : ∀ k : Fin 4, w 1 ⟨7 + k.val, by omega⟩ = 0 := fun k => by
      have h0 : selCpuAlu w * aluOh 9 * w 1 ⟨7 + k.val, by omega⟩ = Goldilocks.zero := by
        refine hmemAlu _ ?_; unfold cpuAluResiduals
        exact List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
      exact gl_mul_eq_zero_of_one h1_9 h0
    have hen_0 : ∀ k : Fin 5, w 0 ⟨5 + k.val, by omega⟩ = 0 := fun k => by
      have h0 : selCpuAlu w * aluOh 9 * w 0 ⟨5 + k.val, by omega⟩ = Goldilocks.zero := by
        refine hmemAlu _ ?_; unfold cpuAluResiduals
        exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
      exact gl_mul_eq_zero_of_one h1_9 h0
    refine ⟨rfl, hr0_1, hpc_h, hst_0, hrn_0 0, hrn_0 1, hrn_0 2, hrn_0 3,
      hen_0 0, hen_0 1, hen_0 2, hen_0 3, hen_0 4, ?_⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr a0F.isLt, hr0_1]
    have h1eq : ((1 : Goldilocks) == Goldilocks.one) = true := by decide
    simp [h1eq]

/-- **`s_CpuMemExt` (`op = 10..17`) Exact Micro-VM Step Soundness (Uses `ext5Fma_refines_mul_add`!):**
Whenever `selCpuMemExt w = 1`, `cpuMemExtResiduals w = 0`, `step < 2^24`, and the memory cell
`(addr = (r1 + imm).toNat < memSize)` holds `fb = mem addr` (with `dt < 2^24` when memory-enabled),
the transition refines `vmStep` for the exact opcode `op ∈ 10..17` AND proves `prevTs ≤ step`! -/
theorem sCpuMemExt_row_sound (w : MacroRow Goldilocks) (hsMe : selCpuMemExt w = 1)
    (hres : ∀ r ∈ cpuMemExtResiduals w, r = Goldilocks.zero)
    (step pc : Nat) (hstep_lt : step < 2 ^ 24) (_hpc_lt : pc < pcHaltSentinel)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwPc : w 1 1 = Goldilocks.ofNat pc)
    (a2 : Nat)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5)
    (hMemOk : (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
      (w 1 3 + w 1 19).toNat < memSize ∧
      mem (w 1 3 + w 1 19).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩)
    (hDtOk : (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
      ∃ dt0 dt1 dt2 : Nat, dt0 < 256 ∧ dt1 < 256 ∧ dt2 < 256 ∧
        w 2 6 = Goldilocks.ofNat dt0 ∧ w 2 7 = Goldilocks.ofNat dt1 ∧ w 2 8 = Goldilocks.ofNat dt2 ∧
        (w 2 5).toNat ≤ 2 ^ 24)
    (tape : VmTape) :
    ∃ (op a0 a1 : Nat), 10 ≤ op ∧ op < 18 ∧ a0 < 5 ∧ a1 < 2 ∧
      w 1 15 = Goldilocks.ofNat op ∧ w 1 16 = Goldilocks.ofNat a0 ∧ w 1 17 = Goldilocks.ofNat a1 ∧
      (w 2 10 = if op = 11 then 1 else 0) ∧
      (op ≤ 14 → (w 2 5).toNat ≤ step) ∧
      let stCur : VmState :=
        { step, pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, mem }
      let ins : VmInstr := { op, a0, a1, a2, imm := w 1 19 }
      ∃ stNext : VmState,
        vmStep pubIo memSize tape ins stCur = some (Sum.inr stNext) ∧
        stNext.step = step + 1 ∧
        w 1 11 = Goldilocks.ofNat (step + 1) ∧
        w 1 6 = Goldilocks.ofNat stNext.pc ∧
        w 1 7 = stNext.r0 ∧ w 1 8 = stNext.r1 ∧ w 1 9 = stNext.r2 ∧ w 1 10 = stNext.r3 ∧
        stNext.e = ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ ∧
        (op = 11 → stNext.mem = fun a => if a == (w 1 3 + w 1 19).toNat then stCur.e else mem a) ∧
        (op ≠ 11 → stNext.mem = mem) := by
  -- Note `cpuMemExtResiduals` is left-associative (matching `gadgets.rs:814-897`):
  -- `((((((fmaRes ++ baseRes) ++ meOhBools) ++ meOhAux) ++ limbRes) ++ ctrlPostLimb) ++ bindRes)`
  -- 1. Refine Bank-0 inline `Ext5` FMA via `Ext5AirSound.ext5Fma_refines_mul_add`!
  have hFma : ext5OfCoords (fun k : Fin 5 => w 0 ⟨15 + k.val, by omega⟩) =
      ext5OfCoords (fun k : Fin 5 => w 0 ⟨k.val, by omega⟩) *
      ext5OfCoords (fun k : Fin 5 => w 0 ⟨5 + k.val, by omega⟩) +
      ext5OfCoords (fun k : Fin 5 => w 0 ⟨10 + k.val, by omega⟩) := by
    refine ext5Fma_refines_mul_add _ _ _ _ (fun r hr => ?_)
    exact hres r (by
      unfold cpuMemExtResiduals; rw [hsMe]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))))))
  have hFma_eq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
      ((⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5).mul
        ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩).add
        ⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ := by
    apply toModel_injective
    have hz := congrArg GoldilocksExt5.toModel hFma
    rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul] at hz
    rw [ext5_toModel_add, ext5_toModel_mul]
    exact hz
  -- 2. Base invariants (`pcNext, stepNext, r1..3, a1 ∈ {0, 1}`)
  have hbase : ∀ (i : Nat) (hi : i < 6),
      ([ selCpuMemExt w * (w 1 6 - (w 1 1 + 1)),
         selCpuMemExt w * (w 1 11 - (w 1 0 + 1)),
         selCpuMemExt w * (w 1 8 - w 1 3),
         selCpuMemExt w * (w 1 9 - w 1 4),
         selCpuMemExt w * (w 1 10 - w 1 5),
         selCpuMemExt w * w 1 17 * (w 1 17 - 1) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_; unfold cpuMemExtResiduals
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hi))))))
  have hpcNext : w 1 6 = Goldilocks.ofNat (pc + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hbase 0 (by decide)))
    apply toZMod_injective
    rw [h, hwPc, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hstepNext : w 1 11 = Goldilocks.ofNat (step + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hbase 1 (by decide)))
    apply toZMod_injective
    rw [h, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hr1' : w 1 8 = w 1 3 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hbase 2 (by decide)))
  have hr2' : w 1 9 = w 1 4 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hbase 3 (by decide)))
  have hr3' : w 1 10 = w 1 5 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hbase 4 (by decide)))
  have ha1_bool : w 1 17 = 0 ∨ w 1 17 = 1 :=
    gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMe (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod (hbase 5 (by decide))
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have ha1_ex : ∃ a1 : Nat, a1 < 2 ∧ w 1 17 = Goldilocks.ofNat a1 := by
    rcases ha1_bool with h0 | h1
    · exact ⟨0, by decide, h0⟩
    · exact ⟨1, by decide, h1⟩
  obtain ⟨a1, ha1_lt, hwA1⟩ := ha1_ex
  -- 3. One-hot `meOh : Fin 8` and `limbOh : Fin 5`
  let meOh : Fin 8 → Goldilocks := fun k => w 2 ⟨9 + k.val, by omega⟩
  let limbOh : Fin 5 → Goldilocks := fun k =>
    match k.val with
    | 0 => w 2 17 | 1 => w 2 18 | 2 => w 2 19 | 3 => w 3 1 | _ => w 3 2
  have hmeBool : ∀ k : Fin 8, meOh k = 0 ∨ meOh k = 1 := fun k => by
    have h0 : selCpuMemExt w * meOh k * (meOh k - 1) = Goldilocks.zero := by
      refine hres _ ?_; unfold cpuMemExtResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMe (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hlimbBool : ∀ k : Fin 5, limbOh k = 0 ∨ limbOh k = 1 := fun k => by
    have h0 : selCpuMemExt w * limbOh k * (limbOh k - 1) = Goldilocks.zero := by
      refine hres _ ?_; unfold cpuMemExtResiduals
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self⟩)))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMe (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hctrl : ∀ (i : Nat) (hi : i < 8),
      let meOhSum := meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4 + meOh 5 + meOh 6 + meOh 7
      let meOpVal := fieldOfNat 10 + meOh 1 + fieldOfNat 2 * meOh 2 + fieldOfNat 3 * meOh 3 +
        fieldOfNat 4 * meOh 4 + fieldOfNat 5 * meOh 5 + fieldOfNat 6 * meOh 6 + fieldOfNat 7 * meOh 7
      let limbSum := limbOh 0 + limbOh 1 + limbOh 2 + limbOh 3 + limbOh 4
      let limbIdx := limbOh 1 + fieldOfNat 2 * limbOh 2 + fieldOfNat 3 * limbOh 3 + fieldOfNat 4 * limbOh 4
      let cMemEn := meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4
      let meKeepR0 := (1 : Goldilocks) - meOh 0 - meOh 7
      ([ selCpuMemExt w * (meOhSum - 1),
         selCpuMemExt w * (w 1 15 - meOpVal),
         selCpuMemExt w * (limbSum - 1),
         selCpuMemExt w * (w 1 16 - limbIdx),
         selCpuMemExt w * cMemEn *
           ((w 1 0 - w 2 5) - (w 2 6 + fieldOfNat 256 * w 2 7 + fieldOfNat 65536 * w 2 8)),
         selCpuMemExt w * meKeepR0 * (w 1 7 - w 1 2),
         selCpuMemExt w * meOh 0 * (w 1 7 - w 0 5),
         selCpuMemExt w * meOh 7 * (w 1 7 - w 3 0) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_; unfold cpuMemExtResiduals
    let meOhSum := meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4 + meOh 5 + meOh 6 + meOh 7
    let meOpVal := fieldOfNat 10 + meOh 1 + fieldOfNat 2 * meOh 2 + fieldOfNat 3 * meOh 3 +
      fieldOfNat 4 * meOh 4 + fieldOfNat 5 * meOh 5 + fieldOfNat 6 * meOh 6 + fieldOfNat 7 * meOh 7
    let limbSum := limbOh 0 + limbOh 1 + limbOh 2 + limbOh 3 + limbOh 4
    let limbIdx := limbOh 1 + fieldOfNat 2 * limbOh 2 + fieldOfNat 3 * limbOh 3 + fieldOfNat 4 * limbOh 4
    let cMemEn := meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4
    let meKeepR0 := (1 : Goldilocks) - meOh 0 - meOh 7
    have hm : _ ∈
        [ selCpuMemExt w * (meOhSum - 1),
          selCpuMemExt w * (w 1 15 - meOpVal) ] ++
        [ selCpuMemExt w * (limbSum - 1),
          selCpuMemExt w * (w 1 16 - limbIdx),
          selCpuMemExt w * cMemEn *
            ((w 1 0 - w 2 5) - (w 2 6 + fieldOfNat 256 * w 2 7 + fieldOfNat 65536 * w 2 8)),
          selCpuMemExt w * meKeepR0 * (w 1 7 - w 1 2),
          selCpuMemExt w * meOh 0 * (w 1 7 - w 0 5),
          selCpuMemExt w * meOh 7 * (w 1 7 - w 3 0) ] :=
      List.getElem_mem hi
    rcases List.mem_append.mp hm with h1 | h2
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ h1)))
    · exact List.mem_append_left _ (List.mem_append_right _ h2)
  have hmeSum : ((List.finRange 8).map meOh).sum = 1 := by
    rw [gl_sum_fin8]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hctrl 0 (by decide)))
  obtain ⟨kOp, hkOp1, hkOp0⟩ := gl_oneHot_unique (by decide) meOh hmeBool hmeSum
  have hlimbSum : ((List.finRange 5).map limbOh).sum = 1 := by
    rw [gl_sum_fin5]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hctrl 2 (by decide)))
  obtain ⟨a0F, ha01, ha00⟩ := gl_oneHot_unique (by decide) limbOh hlimbBool hlimbSum
  have hme_eval : ∀ k : Fin 8, meOh k = if k = kOp then 1 else 0 := fun k => by
    by_cases h : k = kOp
    · subst h; simp [hkOp1]
    · simp [h, hkOp0 k h]
  have hlimb_eval : ∀ k : Fin 5, limbOh k = if k = a0F then 1 else 0 := fun k => by
    by_cases h : k = a0F
    · subst h; simp [ha01]
    · simp [h, ha00 k h]
  have hwOp : w 1 15 = Goldilocks.ofNat (10 + kOp.val) := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hctrl 1 (by decide)))
    rw [h0, hme_eval 1, hme_eval 2, hme_eval 3, hme_eval 4, hme_eval 5, hme_eval 6, hme_eval 7]
    fin_cases kOp <;> decide
  have hwA0 : w 1 16 = Goldilocks.ofNat a0F.val := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hctrl 3 (by decide)))
    rw [h0, hlimb_eval 1, hlimb_eval 2, hlimb_eval 3, hlimb_eval 4]
    fin_cases a0F <;> decide
  have heSel : w 3 0 = w 2 ⟨a0F.val, by omega⟩ := by
    have h0 : selCpuMemExt w * limbOh a0F * (w 3 0 - w 2 ⟨a0F.val, by omega⟩) = Goldilocks.zero := by
      refine hres _ ?_; unfold cpuMemExtResiduals
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a0F, List.mem_finRange a0F,
          List.mem_cons_of_mem _ List.mem_cons_self⟩)))
    have h1 : selCpuMemExt w * limbOh a0F = 1 := by rw [hsMe, ha01]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 h0)
  -- Pre-prove all subset-selector `= 1` facts ONCE before `fin_cases kOp`!
  have hEn_of : kOp.val ≤ 4 → meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4 = 1 := fun hle => by
    rw [hme_eval 0, hme_eval 1, hme_eval 2, hme_eval 3, hme_eval 4]
    fin_cases kOp <;> simp at hle ⊢ <;> decide
  have hfaZero_of : kOp.val ∈ [0, 1, 7] → selCpuMemExt w * (meOh 0 + meOh 1 + meOh 7) = 1 := fun hm => by
    rw [hsMe, hme_eval 0, hme_eval 1, hme_eval 7]; fin_cases kOp <;> simp at hm <;> decide
  have hfaE_of : kOp.val ∈ [2, 5, 6] → selCpuMemExt w * (meOh 2 + meOh 5 + meOh 6) = 1 := fun hm => by
    rw [hsMe, hme_eval 2, hme_eval 5, hme_eval 6]; fin_cases kOp <;> simp at hm <;> decide
  have hfdE_of : kOp.val ∈ [1, 3, 4, 7] → selCpuMemExt w * (meOh 1 + meOh 3 + meOh 4 + meOh 7) = 1 := fun hm => by
    rw [hsMe, hme_eval 1, hme_eval 3, hme_eval 4, hme_eval 7]; fin_cases kOp <;> simp at hm <;> decide
  have hfdZero_of : kOp.val ∈ [2, 5] → selCpuMemExt w * (meOh 2 + meOh 5) = 1 := fun hm => by
    rw [hsMe, hme_eval 2, hme_eval 5]; fin_cases kOp <;> simp at hm <;> decide
  have hkeepR0_of : kOp.val ∈ [1, 2, 3, 4, 5, 6] → selCpuMemExt w * ((1 : Goldilocks) - meOh 0 - meOh 7) = 1 := fun hm => by
    rw [hsMe, hme_eval 0, hme_eval 7]; fin_cases kOp <;> simp at hm <;> decide
  have hme_one : selCpuMemExt w * meOh kOp = 1 := by rw [hsMe, hkOp1]; decide
  have hme1_eq : w 2 10 = if 10 + kOp.val = 11 then 1 else 0 := by
    change meOh 1 = _; rw [hme_eval 1]; fin_cases kOp <;> decide
  -- `prevTs ≤ step` whenever `cMemEn = 1` (i.e. `kOp.val ≤ 4`, `op ≤ 14`)!
  have hprevLe : (meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4 = 1) → (w 2 5).toNat ≤ step := fun hEn => by
    obtain ⟨dt0, dt1, dt2, hd0, hd1, hd2, hwd0, hwd1, hwd2, hprev_le⟩ := hDtOk hEn
    have h1 : selCpuMemExt w * (meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4) = 1 := by rw [hsMe, hEn]; decide
    have hdt := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hctrl 4 (by decide)))
    have hz : ((step : Nat) : GoldilocksField) =
        ((w 2 5).toNat : GoldilocksField) + ((dt0 + 256 * dt1 + 65536 * dt2 : Nat) : GoldilocksField) := by
      have h := congrArg Goldilocks.toZMod hdt
      rw [hwStep, hwd0, hwd1, hwd2, Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul,
        Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_fieldOfNat, toZMod_ofNat, toZMod_ofNat,
        toZMod_ofNat, toZMod_ofNat] at h
      have hprev : Goldilocks.toZMod (w 2 5) = ((w 2 5).toNat : GoldilocksField) := by
        rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
      rw [hprev] at h
      push_cast; linear_combination h
    have hnat : step = (w 2 5).toNat + (dt0 + 256 * dt1 + 65536 * dt2) := by
      apply gl_ofNat_inj_of_lt
      · unfold Goldilocks.order; omega
      · unfold Goldilocks.order; omega
      · apply toZMod_injective; rw [toZMod_ofNat, toZMod_ofNat]; push_cast at hz ⊢; exact hz
    omega
  -- Helper to extract any `bindRes` residual for `k : Fin 5` (`bindRes` is the RIGHTMOST segment!)
  have hbind : ∀ (k : Fin 5) (idx : Nat) (hi : idx < 11),
      let faZero := meOh 0 + meOh 1 + meOh 7
      let faE := meOh 2 + meOh 5 + meOh 6
      let fdE := meOh 1 + meOh 3 + meOh 4 + meOh 7
      let fdZero := meOh 2 + meOh 5
      let k0One : Goldilocks := if k.val == 0 then 1 else 0
      let k0Neg : Goldilocks := if k.val == 0 then -(1 : Goldilocks) else 0
      let k0R0 : Goldilocks := if k.val == 0 then w 1 2 else 0
      let k1A1 : Goldilocks := if k.val == 1 then w 1 17 else 0
      ([ selCpuMemExt w * faZero * w 0 ⟨k.val, by omega⟩,
         selCpuMemExt w * faE * (w 0 ⟨k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selCpuMemExt w * meOh 3 * (w 0 ⟨k.val, by omega⟩ - k0One),
         selCpuMemExt w * meOh 4 * (w 0 ⟨k.val, by omega⟩ - k0Neg),
         selCpuMemExt w * meOh 5 * (w 0 ⟨5 + k.val, by omega⟩ - k0R0),
         selCpuMemExt w * meOh 6 * (w 0 ⟨5 + k.val, by omega⟩ - k1A1),
         selCpuMemExt w * meOh 7 * w 0 ⟨5 + k.val, by omega⟩,
         selCpuMemExt w * meOh 0 * (w 0 ⟨10 + k.val, by omega⟩ - w 0 ⟨5 + k.val, by omega⟩),
         selCpuMemExt w * fdE * (w 0 ⟨10 + k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selCpuMemExt w * fdZero * w 0 ⟨10 + k.val, by omega⟩,
         selCpuMemExt w * meOh 6 * (w 0 ⟨10 + k.val, by omega⟩ - k0R0) ][idx]'hi) =
        Goldilocks.zero := fun k idx hi => by
    refine hres _ ?_; unfold cpuMemExtResiduals
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.getElem_mem hi⟩)
  have hExt5_mk : ∀ {a b : GoldilocksExt5},
      a.c0 = b.c0 → a.c1 = b.c1 → a.c2 = b.c2 → a.c3 = b.c3 → a.c4 = b.c4 → a = b := by
    intro a b h0 h1 h2 h3 h4; cases a; cases b; congr
  have hmul_zero : ∀ x : GoldilocksExt5, GoldilocksExt5.zero.mul x = GoldilocksExt5.zero := fun x =>
    toModel_injective (by rw [ext5_toModel_mul, ext5_toModel_zero, zero_mul])
  have hzero_add : ∀ x : GoldilocksExt5, GoldilocksExt5.zero.add x = x := fun x =>
    toModel_injective (by rw [ext5_toModel_add, ext5_toModel_zero, zero_add])
  have hadd_zero : ∀ x : GoldilocksExt5, x.add GoldilocksExt5.zero = x := fun x =>
    toModel_injective (by rw [ext5_toModel_add, ext5_toModel_zero, add_zero])
  have hone_mul : ∀ x : GoldilocksExt5, GoldilocksExt5.one.mul x = x := fun x =>
    toModel_injective (by rw [ext5_toModel_mul, ext5_toModel_one, one_mul])
  have hneg_one_mul : ∀ x y : GoldilocksExt5,
      ((⟨-(1 : Goldilocks), 0, 0, 0, 0⟩ : GoldilocksExt5).mul x).add y = y.sub x := fun x y =>
    toModel_injective (by
      rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub]
      have hneg1 : GoldilocksExt5.toModel ⟨-(1 : Goldilocks), 0, 0, 0, 0⟩ = (-1 : Fp5Model) := by
        have h : (⟨-(1 : Goldilocks), 0, 0, 0, 0⟩ : GoldilocksExt5) = GoldilocksExt5.one.neg := by
          decide
        rw [h, ext5_toModel_neg, ext5_toModel_one]
      rw [hneg1]; exact fp5_neg_one_mul_add _ _)
  refine ⟨10 + kOp.val, a0F.val, a1, by omega, by omega, a0F.isLt, ha1_lt, hwOp, hwA0, hwA1, hme1_eq, ?_, ?_⟩
  · intro hle
    exact hprevLe (hEn_of (by omega))
  · -- Dispatch all 8 opcodes `10..17` cleanly (explicit `stNext` in every branch!)
    have hguard : (decide (a0F.val ≥ 5) || decide (a1 ≥ 2)) = false := by
      simp [not_le.mpr a0F.isLt, not_le.mpr ha1_lt]
    have hadd_eq : (w 1 3).add (w 1 19) = w 1 3 + w 1 19 := rfl
    fin_cases kOp
    · -- `op = 10`: `LOAD_MEM`
      obtain ⟨haddr, hmem⟩ := hMemOk (hEn_of (by decide))
      have hfa0 : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = GoldilocksExt5.zero := by
        have h1 := hfaZero_of (by decide)
        exact hExt5_mk (gl_mul_eq_zero_of_one h1 (hbind 0 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 1 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 2 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 3 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 4 0 (by decide)))
      have hfd_fb : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ := by
        have h1 : selCpuMemExt w * meOh 0 = 1 := hme_one
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 7 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 7 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 7 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 7 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 7 (by decide))))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) = mem (w 1 3 + w 1 19).toNat := by
        rw [hFma_eq, hfa0, hmul_zero, hzero_add, hfd_fb, hmem]
      have h1_0 : selCpuMemExt w * meOh 0 = 1 := hme_one
      have hr0' : w 1 7 = (mem (w 1 3 + w 1 19).toNat).c0 := by
        rw [hmem]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_0 (hctrl 6 (by decide)))
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := (mem (w 1 3 + w 1 19).toNat).c0,
          r1 := w 1 3, r2 := w 1 4, r3 := w 1 5, e := mem (w 1 3 + w 1 19).toNat, mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext, hr0', hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, hadd_eq,
        not_le.mpr haddr, stN]
    · -- `op = 11`: `STORE_MEM`
      obtain ⟨haddr, _⟩ := hMemOk (hEn_of (by decide))
      have hfa0 : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = GoldilocksExt5.zero := by
        have h1 := hfaZero_of (by decide)
        exact hExt5_mk (gl_mul_eq_zero_of_one h1 (hbind 0 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 1 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 2 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 3 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 4 0 (by decide)))
      have hfd_e : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfdE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 8 (by decide))))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        rw [hFma_eq, hfa0, hmul_zero, hzero_add, hfd_e]
      have hkeep := hkeepR0_of (by decide)
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩,
          mem := fun a => if a == (w 1 3 + w 1 19).toNat then ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ else mem a }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext,
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep (hctrl 5 (by decide))),
        hr1', hr2', hr3', hfo.symm, fun _ => rfl, fun h => absurd rfl h⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, hadd_eq,
        not_le.mpr haddr, stN]
    · -- `op = 12`: `EXT5_MUL_MEM`
      obtain ⟨haddr, hmem⟩ := hMemOk (hEn_of (by decide))
      have hfa_e : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfaE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 1 (by decide))))
      have hfd0 : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = GoldilocksExt5.zero := by
        have h1 := hfdZero_of (by decide)
        exact hExt5_mk (gl_mul_eq_zero_of_one h1 (hbind 0 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 1 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 2 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 3 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 4 9 (by decide)))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
          (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).mul (mem (w 1 3 + w 1 19).toNat) := by
        rw [hFma_eq, hfa_e, hfd0, hadd_zero, hmem]
      have hkeep := hkeepR0_of (by decide)
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).mul (mem (w 1 3 + w 1 19).toNat), mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext,
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep (hctrl 5 (by decide))),
        hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, hadd_eq,
        not_le.mpr haddr, stN]
    · -- `op = 13`: `EXT5_ADD_MEM`
      obtain ⟨haddr, hmem⟩ := hMemOk (hEn_of (by decide))
      have hfa1 : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = GoldilocksExt5.one := by
        have h1 : selCpuMemExt w * meOh 3 = 1 := hme_one
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 2 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 2 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 2 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 2 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 2 (by decide))))
      have hfd_e : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfdE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 8 (by decide))))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
          (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).add (mem (w 1 3 + w 1 19).toNat) := by
        apply toModel_injective
        rw [hFma_eq, hfa1, hone_mul, hfd_e, hmem, ext5_toModel_add, ext5_toModel_add]
        exact fp5_add_comm_ring _ _
      have hkeep := hkeepR0_of (by decide)
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).add (mem (w 1 3 + w 1 19).toNat), mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext,
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep (hctrl 5 (by decide))),
        hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, hadd_eq,
        not_le.mpr haddr, stN]
    · -- `op = 14`: `EXT5_SUB_MEM`
      obtain ⟨haddr, hmem⟩ := hMemOk (hEn_of (by decide))
      have hfaN : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = ⟨-(1 : Goldilocks), 0, 0, 0, 0⟩ := by
        have h1 : selCpuMemExt w * meOh 4 = 1 := hme_one
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 3 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 3 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 3 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 3 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 3 (by decide))))
      have hfd_e : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfdE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 8 (by decide))))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
          (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).sub (mem (w 1 3 + w 1 19).toNat) := by
        rw [hFma_eq, hfaN, hfd_e, hneg_one_mul, hmem]
      have hkeep := hkeepR0_of (by decide)
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).sub (mem (w 1 3 + w 1 19).toNat), mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext,
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep (hctrl 5 (by decide))),
        hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, hadd_eq,
        not_le.mpr haddr, stN]
    · -- `op = 15`: `EXT5_MUL_R0`
      have hfa_e : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfaE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 1 (by decide))))
      have hfb_r0 : (⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ : GoldilocksExt5) = GoldilocksExt5.embed (w 1 2) := by
        have h1 : selCpuMemExt w * meOh 5 = 1 := hme_one
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 4 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 4 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 4 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 4 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 4 (by decide))))
      have hfd0 : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = GoldilocksExt5.zero := by
        have h1 := hfdZero_of (by decide)
        exact hExt5_mk (gl_mul_eq_zero_of_one h1 (hbind 0 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 1 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 2 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 3 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 4 9 (by decide)))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
          (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).mul (GoldilocksExt5.embed (w 1 2)) := by
        rw [hFma_eq, hfa_e, hfb_r0, hfd0, hadd_zero]
      have hkeep := hkeepR0_of (by decide)
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).mul (GoldilocksExt5.embed (w 1 2)), mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext,
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep (hctrl 5 (by decide))),
        hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, stN]
    · -- `op = 16`: `EXT5_MUL_X_ADD_R0`
      have hfa_e : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfaE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 1 (by decide))))
      have hfb_x : (⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ : GoldilocksExt5) = ⟨0, Goldilocks.ofNat a1, 0, 0, 0⟩ := by
        have h1 : selCpuMemExt w * meOh 6 = 1 := hme_one
        rw [← hwA1]
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 5 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 5 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 5 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 5 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 5 (by decide))))
      have hfd_r0 : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = GoldilocksExt5.embed (w 1 2) := by
        have h1 : selCpuMemExt w * meOh 6 = 1 := hme_one
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 10 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 10 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 10 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 10 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 10 (by decide))))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
          ((⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).mul ⟨0, Goldilocks.ofNat a1, 0, 0, 0⟩).add
            (GoldilocksExt5.embed (w 1 2)) := by
        rw [hFma_eq, hfa_e, hfb_x, hfd_r0]
      have hkeep := hkeepR0_of (by decide)
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := ((⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).mul ⟨0, Goldilocks.ofNat a1, 0, 0, 0⟩).add
            (GoldilocksExt5.embed (w 1 2)), mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext,
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep (hctrl 5 (by decide))),
        hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, stN]
      rfl
    · -- `op = 17`: `EXT5_GET_LIMB`
      have hfa0 : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = GoldilocksExt5.zero := by
        have h1 := hfaZero_of (by decide)
        exact hExt5_mk (gl_mul_eq_zero_of_one h1 (hbind 0 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 1 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 2 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 3 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 4 0 (by decide)))
      have hfd_e : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfdE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 8 (by decide))))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        rw [hFma_eq, hfa0, hmul_zero, hzero_add, hfd_e]
      have h1_7 : selCpuMemExt w * meOh 7 = 1 := hme_one
      have hr0' : w 1 7 = ext5GetLimb ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ a0F.val := by
        have h := (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_7 (hctrl 7 (by decide)))).trans heSel
        fin_cases a0F <;> exact h
      let stN : VmState :=
        { step := step + 1, pc := pc + 1,
          r0 := ext5GetLimb ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ a0F.val,
          r1 := w 1 3, r2 := w 1 4, r3 := w 1 5, e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext, hr0', hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, stN]

/-- **`s_CpuIo` (`op = 18..25`) Exact Micro-VM Step Soundness:**
Whenever `selCpuIo w = 1`, `cpuIoResiduals w = 0`, `step < 2^24`, and the single RPC bus call
emitted by `ioOh[k] = 1` matches `pubIo` / `d_chain` / `d_merkle` / `d_pack` / `B2Fin`,
the transition refines `vmStep` for the exact opcode `op ∈ 18..25`! -/
theorem sCpuIo_row_sound (w : MacroRow Goldilocks) (hsIo : selCpuIo w = 1)
    (hres : ∀ r ∈ cpuIoResiduals w, r = Goldilocks.zero)
    (step pc a0 a1 a2 : Nat) (hstep_lt : step < 2 ^ 24)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwPc : w 1 1 = Goldilocks.ofNat pc)
    (hwA1 : w 1 17 = Goldilocks.ofNat a1)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5) (tape : VmTape)
    (hRpc :
      (w 2 0 = 1 → pubIo (w 1 3 + w 1 19).toNat = some (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
      (w 2 1 = 1 → a1 < 2 ∧ (w 1 3).toNat < 2 ^ 32 ∧ (w 1 4).toNat < 2 ∧
        (a1 = 1 → (w 1 5).toNat < numBlake2bDomains) ∧
        tape.b2Table (w 1 2).toNat =
          Blake2b.compress (if a1 = 1 then blake2bDomainH0 (w 1 5).toNat else tape.b2Table (w 1 5).toNat)
            (packTableBlock tape.packTable (w 1 2).toNat)
            (w 1 3).toNat.toUInt64 0 (w 1 4 == Goldilocks.one)) ∧
      (w 2 2 = 1 → a1 < 2 ∧
        tape.b2Table (w 1 2).toNat =
          (if a1 = 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress).compressPair
            (tape.b2Table (w 1 3).toNat) (tape.b2Table (w 1 4).toNat)) ∧
      (w 2 3 = 1 → tape.packTable (w 1 2).toNat = ((w 1 3).toNat.toUInt64, (w 1 4).toNat.toUInt64)) ∧
      (w 2 4 = 1 → (w 1 2).toNat < 2 ^ 32 ∧ (w 1 3).toNat < 2 ^ 32 ∧
        (w 1 4).toNat < 2 ^ 32 ∧ (w 1 5).toNat < 2 ^ 32 ∧
        tape.packTable (w 0 0).toNat =
          ((w 1 2).toNat.toUInt64 ||| ((w 1 3).toNat.toUInt64 <<< 32),
           (w 1 4).toNat.toUInt64 ||| ((w 1 5).toNat.toUInt64 <<< 32))) ∧
      (w 2 5 = 1 →
        let d := tape.b2Table (w 1 3).toNat
        tape.packTable (w 1 2).toNat = (d.w0, d.w1) ∧
        tape.packTable ((w 1 2).toNat + 1) = (d.w2, d.w3) ∧
        tape.packTable ((w 1 2).toNat + 2) = (d.w4, d.w5) ∧
        tape.packTable ((w 1 2).toNat + 3) = (d.w6, d.w7)) ∧
      (w 2 6 = 1 → a1 < 4 ∧
        digest64LaneLimbs (tape.b2Table (w 1 2).toNat) a1 = (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
      (w 2 7 = 1 →
        (a1 = 1 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2 ^ 32) ∧
                  w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2 ^ 32)) ∨
        (a1 = 2 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 256) ∧
                  w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 256)) ∨
        (a1 = 3 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2) ∧
                  w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2)))) :
    ∃ op : Nat, 18 ≤ op ∧ op < 26 ∧ w 1 15 = Goldilocks.ofNat op ∧
      let stCur : VmState :=
        { step, pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
      let ins : VmInstr := { op, a0, a1, a2, imm := w 1 19 }
      ∃ stNext : VmState,
        vmStep pubIo memSize tape ins stCur = some (Sum.inr stNext) ∧
        stNext.step = step + 1 ∧
        w 1 11 = Goldilocks.ofNat (step + 1) ∧
        w 1 6 = Goldilocks.ofNat stNext.pc ∧
        w 1 7 = stNext.r0 ∧ w 1 8 = stNext.r1 ∧ w 1 9 = stNext.r2 ∧ w 1 10 = stNext.r3 ∧
        stNext.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ ∧
        stNext.mem = mem := by
  let ioOh : Fin 8 → Goldilocks := fun k => w 2 ⟨k.val, by omega⟩
  have hioBool : ∀ k : Fin 8, ioOh k = 0 ∨ ioOh k = 1 := fun k => by
    have h0 : selCpuIo w * ioOh k * (ioOh k - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold cpuIoResiduals
      exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsIo (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have htail : ∀ (i : Nat) (hi : i < 8),
      let ioSum := ioOh 0 + ioOh 1 + ioOh 2 + ioOh 3 + ioOh 4 + ioOh 5 + ioOh 6 + ioOh 7
      let ioOpVal := fieldOfNat 18 + ioOh 1 + fieldOfNat 2 * ioOh 2 + fieldOfNat 3 * ioOh 3 +
        fieldOfNat 4 * ioOh 4 + fieldOfNat 5 * ioOh 5 + fieldOfNat 6 * ioOh 6 + fieldOfNat 7 * ioOh 7
      let keepR01 := ioOh 1 + ioOh 2 + ioOh 3 + ioOh 4 + ioOh 5
      let keepR23 := keepR01 + ioOh 7
      ([ selCpuIo w * (ioSum - 1),
         selCpuIo w * (w 1 15 - ioOpVal),
         selCpuIo w * (w 1 6 - (w 1 1 + 1)),
         selCpuIo w * (w 1 11 - (w 1 0 + 1)),
         selCpuIo w * keepR01 * (w 1 7 - w 1 2),
         selCpuIo w * keepR01 * (w 1 8 - w 1 3),
         selCpuIo w * keepR23 * (w 1 9 - w 1 4),
         selCpuIo w * keepR23 * (w 1 10 - w 1 5) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_
    unfold cpuIoResiduals
    exact List.mem_append_right _ (List.getElem_mem hi)
  have hsum : ((List.finRange 8).map ioOh).sum = 1 := by
    rw [gl_sum_fin8]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsIo (htail 0 (by decide)))
  obtain ⟨kOp, hkOp1, hkOp0⟩ := gl_oneHot_unique (by decide) ioOh hioBool hsum
  have hio_eval : ∀ k : Fin 8, ioOh k = if k = kOp then 1 else 0 := fun k => by
    by_cases h : k = kOp
    · subst h; simp [hkOp1]
    · simp [h, hkOp0 k h]
  have hwOp : w 1 15 = Goldilocks.ofNat (18 + kOp.val) := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsIo (htail 1 (by decide)))
    rw [h0, hio_eval 1, hio_eval 2, hio_eval 3, hio_eval 4, hio_eval 5, hio_eval 6, hio_eval 7]
    fin_cases kOp <;> decide
  have hkeep01_of : kOp.val ∈ [1, 2, 3, 4, 5] →
      selCpuIo w * (ioOh 1 + ioOh 2 + ioOh 3 + ioOh 4 + ioOh 5) = 1 := fun hm => by
    rw [hsIo, hio_eval 1, hio_eval 2, hio_eval 3, hio_eval 4, hio_eval 5]
    fin_cases kOp <;> simp at hm <;> decide
  have hkeep23_of : kOp.val ∈ [1, 2, 3, 4, 5, 7] →
      selCpuIo w * (ioOh 1 + ioOh 2 + ioOh 3 + ioOh 4 + ioOh 5 + ioOh 7) = 1 := fun hm => by
    rw [hsIo, hio_eval 1, hio_eval 2, hio_eval 3, hio_eval 4, hio_eval 5, hio_eval 7]
    fin_cases kOp <;> simp at hm <;> decide
  have hpcNext : w 1 6 = Goldilocks.ofNat (pc + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsIo (htail 2 (by decide)))
    apply toZMod_injective
    rw [h, hwPc, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hstepNext : w 1 11 = Goldilocks.ofNat (step + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsIo (htail 3 (by decide)))
    apply toZMod_injective
    rw [h, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  refine ⟨18 + kOp.val, by omega, by omega, hwOp, ?_⟩
  let stNoReg : VmState :=
    { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
      e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
  let stAllReg : VmState :=
    { step := step + 1, pc := pc + 1, r0 := w 1 7, r1 := w 1 8, r2 := w 1 9, r3 := w 1 10,
      e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
  have hadd_eq : (w 1 3).add (w 1 19) = w 1 3 + w 1 19 := rfl
  fin_cases kOp
  · -- `op = 18`: `READ_PUB_IO`
    have hp := hRpc.1 hkOp1
    refine ⟨stAllReg, ?_, rfl, hstepNext, hpcNext, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hadd_eq, hp, stAllReg]
  · -- `op = 19`: `B2_COMPRESS_INIT`
    obtain ⟨ha1, htlo, hf0, hdom, hb2⟩ := hRpc.2.1 hkOp1
    have hkeep01 := hkeep01_of (by decide)
    have hkeep23 := hkeep23_of (by decide)
    refine ⟨stNoReg, ?_, rfl, hstepNext, hpcNext,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 4 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 5 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
    have hg1 : (decide (a1 ≥ 2) || decide ((w 1 3).toNat ≥ 2 ^ 32) || decide ((w 1 4).toNat ≥ 2)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; omega
    have hg2 : ((a1 == 1) && decide ((w 1 5).toNat ≥ numBlake2bDomains)) = false := by
      by_cases h1 : a1 = 1
      · simp [h1, not_le.mpr (hdom h1)]
      · simp [beq_false_of_ne h1]
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hg1, hg2, Bool.false_eq_true, stNoReg]
    have hbeq : (if a1 == 1 then blake2bDomainH0 (w 1 5).toNat else tape.b2Table (w 1 5).toNat) =
        if a1 = 1 then blake2bDomainH0 (w 1 5).toNat else tape.b2Table (w 1 5).toNat := by
      by_cases h1 : a1 = 1 <;> simp [h1]
    rw [hbeq, hb2, beq_self_eq_true]; simp
  · -- `op = 20`: `B2_MERKLE_NODE`
    obtain ⟨ha1, hb2⟩ := hRpc.2.2.1 hkOp1
    have hkeep01 := hkeep01_of (by decide)
    have hkeep23 := hkeep23_of (by decide)
    refine ⟨stNoReg, ?_, rfl, hstepNext, hpcNext,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 4 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 5 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr ha1, stNoReg]
    have hbeq : (if a1 == 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress) =
        if a1 = 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress := by
      by_cases h0 : a1 = 0 <;> simp [h0]
    rw [hbeq, hb2, beq_self_eq_true]; simp
  · -- `op = 21`: `B2_FEED_VAL_PAIR`
    have hpk := hRpc.2.2.2.1 hkOp1
    have hkeep01 := hkeep01_of (by decide)
    have hkeep23 := hkeep23_of (by decide)
    refine ⟨stNoReg, ?_, rfl, hstepNext, hpcNext,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 4 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 5 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hpk, beq_self_eq_true, stNoReg]
  · -- `op = 22`: `B2_FEED_U32_PAIR`
    obtain ⟨hl0, hh0, hl1, hh1, hpk⟩ := hRpc.2.2.2.2.1 hkOp1
    have hkeep01 := hkeep01_of (by decide)
    have hkeep23 := hkeep23_of (by decide)
    refine ⟨stNoReg, ?_, rfl, hstepNext, hpcNext,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 4 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 5 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
    have hg : (decide ((w 1 2).toNat ≥ 2 ^ 32) || decide ((w 1 3).toNat ≥ 2 ^ 32) ||
        decide ((w 1 4).toNat ≥ 2 ^ 32) || decide ((w 1 5).toNat ≥ 2 ^ 32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; omega
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hg, Bool.false_eq_true, hpk, beq_self_eq_true, stNoReg]
  · -- `op = 23`: `B2_FEED_STATE`
    obtain ⟨hp0, hp1, hp2, hp3⟩ := hRpc.2.2.2.2.2.1 hkOp1
    have hkeep01 := hkeep01_of (by decide)
    have hkeep23 := hkeep23_of (by decide)
    refine ⟨stNoReg, ?_, rfl, hstepNext, hpcNext,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 4 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 5 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hp0, hp1, hp2, hp3, beq_self_eq_true,
      Bool.and_self, stNoReg]
  · -- `op = 24`: `B2_READ_OUT_LANE`
    obtain ⟨ha1, hlane⟩ := hRpc.2.2.2.2.2.2.1 hkOp1
    refine ⟨stAllReg, ?_, rfl, hstepNext, hpcNext, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr ha1, hlane, stAllReg]
  · -- `op = 25`: `SPLIT_U64`
    have hsp := hRpc.2.2.2.2.2.2.2 hkOp1
    have hkeep23 := hkeep23_of (by decide)
    rcases hsp with ⟨rfl, hr0', hr1'⟩ | ⟨rfl, hr0', hr1'⟩ | ⟨rfl, hr0', hr1'⟩
    · let stN : VmState :=
        { step := step + 1, pc := pc + 1,
          r0 := Goldilocks.ofNat ((w 1 2).toNat % 2 ^ 32), r1 := Goldilocks.ofNat ((w 1 2).toNat / 2 ^ 32),
          r2 := w 1 4, r3 := w 1 5, e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext, hr0', hr1',
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, stN]
    · let stN : VmState :=
        { step := step + 1, pc := pc + 1,
          r0 := Goldilocks.ofNat ((w 1 2).toNat % 256), r1 := Goldilocks.ofNat ((w 1 2).toNat / 256),
          r2 := w 1 4, r3 := w 1 5, e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext, hr0', hr1',
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, stN]
    · let stN : VmState :=
        { step := step + 1, pc := pc + 1,
          r0 := Goldilocks.ofNat ((w 1 2).toNat % 2), r1 := Goldilocks.ofNat ((w 1 2).toNat / 2),
          r2 := w 1 4, r3 := w 1 5, e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext, hr0', hr1',
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, stN]

/-! ### 3.4 Master `CoreChipAir` v2 Soundness Theorem (`microVm_air_sound`) -/

/-- Discrete `TAG_CPU_EXEC` vertex `(step, pc, r0..r3, e0..e4)` for DAG flow extraction. -/
structure CpuExecVertex where
  step : Nat
  pc   : Nat
  r0   : Goldilocks
  r1   : Goldilocks
  r2   : Goldilocks
  r3   : Goldilocks
  e    : GoldilocksExt5
  deriving DecidableEq

/-- Initial `TAG_CPU_EXEC` vertex `(0, 0, 0..0)` (boundary `-1` in `pub_rat`). -/
def CpuExecVertex.init : CpuExecVertex :=
  ⟨0, 0, 0, 0, 0, 0, GoldilocksExt5.zero⟩

/-- Terminal `TAG_CPU_EXEC` vertex `(0, 0xFFFF, 0..0)` (boundary `+1` in `pub_rat`). -/
def CpuExecVertex.halt : CpuExecVertex :=
  ⟨0, pcHaltSentinel, 0, 0, 0, 0, GoldilocksExt5.zero⟩

/-- Extracted `CoreChipAir` v2 execution trace bundle for a pinned program `(prog, cfg)` and
public I/O `pubIo`.

**Explicit Proof Boundary:** This structure packages the row-level algebraic residuals
(`cpuSharedResiduals`, `cpuAluResiduals`, `cpuMemExtResiduals`, `cpuIoResiduals`) together with
the bus-extracted invariants (`TAG_CPU_EXEC` DAG flow, ROM instruction equality from `s_Rom` +
`d_chain` + `d_pub` + ROM CR, coprocessor RPC tables `packTable`/`b2Table`, and chronological
`mem_consistent`). Extracting a `CoreChipAirV2Trace` from a raw accepting `air_section` proof is
an explicit proof boundary; conditioned on it, `microVm_air_sound` unconditionally proves that
`runMicroVm prog pubIo cfg.memSize (steps + 1) tape = some true`. -/
structure CoreChipAirV2Trace (prog : Array VmInstr) (pubIo : PubIoMap) (cfg : CoreProgramConfig) where
  cfgValid  : cfg.isValid = true
  progLenEq : prog.size = cfg.romLen
  /-- Witnessed coprocessor oracle tables extracted from balanced `TAG_U64_PACK` & `B2Fin` (`TAG_B2_OUT`). -/
  packTable : Nat → UInt64 × UInt64
  b2Table   : Nat → Digest64
  /-- Active `s_CPU` execution macro-rows `(cur, next, row, witScalar, witExt5)`. -/
  cpuRows   : List (CpuExecVertex × CpuExecVertex × MacroRow Goldilocks)
  /-- Every active `s_CPU` row satisfies `coreChipV2Residuals` (in particular `cpuShared` + its chip's residuals)
  and is one of `s_CpuAlu`, `s_CpuMemExt`, `s_CpuIo`. -/
  cpuRows_valid : ∀ entry ∈ cpuRows,
    let (u, v, w) := entry
    u.pc < prog.size ∧ u.step < 2 ^ 24 ∧
    (∀ r ∈ cpuSharedResiduals w, r = Goldilocks.zero) ∧
    (∀ r ∈ cpuAluResiduals w, r = Goldilocks.zero) ∧
    (∀ r ∈ cpuMemExtResiduals w, r = Goldilocks.zero) ∧
    (∀ r ∈ cpuIoResiduals w, r = Goldilocks.zero) ∧
    w 1 0 = Goldilocks.ofNat u.step ∧ w 1 1 = Goldilocks.ofNat u.pc ∧
    w 1 2 = u.r0 ∧ w 1 3 = u.r1 ∧ w 1 4 = u.r2 ∧ w 1 5 = u.r3 ∧
    -- Fetched instruction equals `prog[u.pc]` (authenticated by `s_Rom` + `d_chain` + `d_pub` + ROM CR!)
    (let ins := prog[u.pc]!
     w 1 15 = Goldilocks.ofNat ins.op ∧ w 1 16 = Goldilocks.ofNat ins.a0 ∧
     w 1 17 = Goldilocks.ofNat ins.a1 ∧ w 1 18 = Goldilocks.ofNat ins.a2 ∧
     w 1 19 = ins.imm ∧ ins.op < 256 ∧ ins.a0 < 256 ∧ ins.a1 < 256 ∧ ins.a2 < 256) ∧
    -- Next vertex matches Bank 1 `pc_next, r_next, step_next` (all `< Goldilocks.order`)
    v.pc < Goldilocks.order ∧ v.step < Goldilocks.order ∧
    w 1 6 = Goldilocks.ofNat v.pc ∧
    w 1 7 = v.r0 ∧ w 1 8 = v.r1 ∧ w 1 9 = v.r2 ∧ w 1 10 = v.r3 ∧
    w 1 11 = Goldilocks.ofNat v.step ∧
    -- Exactly one of the 3 `s_CPU` sub-chips is active (mutual exclusion from `sTSubSelector_partition`!):
    ((selCpuAlu w = 1 ∧ selCpuMemExt w = 0 ∧ selCpuIo w = 0 ∧
      u.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ ∧
      v.e = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ ∧
      (w 0 16 = 1 → prog[u.pc]!.a1 < 2 ∧ prog[u.pc]!.a2 < 2)) ∨
     (selCpuMemExt w = 1 ∧ selCpuAlu w = 0 ∧ selCpuIo w = 0 ∧
      u.e = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ ∧
      v.e = ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ ∧
      ((w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
        (w 1 3 + w 1 19).toNat < cfg.memSize ∧
        ∃ dt0 dt1 dt2 : Nat, dt0 < 256 ∧ dt1 < 256 ∧ dt2 < 256 ∧
          w 2 6 = Goldilocks.ofNat dt0 ∧ w 2 7 = Goldilocks.ofNat dt1 ∧
          w 2 8 = Goldilocks.ofNat dt2 ∧ (w 2 5).toNat ≤ 2 ^ 24)) ∨
     (selCpuIo w = 1 ∧ selCpuAlu w = 0 ∧ selCpuMemExt w = 0 ∧
      u.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ ∧
      v.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ ∧
      ((w 2 0 = 1 → pubIo (w 1 3 + w 1 19).toNat = some (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
       (w 2 1 = 1 → prog[u.pc]!.a1 < 2 ∧ (w 1 3).toNat < 2 ^ 32 ∧ (w 1 4).toNat < 2 ∧
         (prog[u.pc]!.a1 = 1 → (w 1 5).toNat < numBlake2bDomains) ∧
         b2Table (w 1 2).toNat =
           Blake2b.compress (if prog[u.pc]!.a1 = 1 then blake2bDomainH0 (w 1 5).toNat else b2Table (w 1 5).toNat)
             (packTableBlock packTable (w 1 2).toNat)
             (w 1 3).toNat.toUInt64 0 (w 1 4 == Goldilocks.one)) ∧
       (w 2 2 = 1 → prog[u.pc]!.a1 < 2 ∧
         b2Table (w 1 2).toNat =
           (if prog[u.pc]!.a1 = 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress).compressPair
             (b2Table (w 1 3).toNat) (b2Table (w 1 4).toNat)) ∧
       (w 2 3 = 1 → packTable (w 1 2).toNat = ((w 1 3).toNat.toUInt64, (w 1 4).toNat.toUInt64)) ∧
       (w 2 4 = 1 → (w 1 2).toNat < 2 ^ 32 ∧ (w 1 3).toNat < 2 ^ 32 ∧
         (w 1 4).toNat < 2 ^ 32 ∧ (w 1 5).toNat < 2 ^ 32 ∧
         packTable (w 0 0).toNat =
           ((w 1 2).toNat.toUInt64 ||| ((w 1 3).toNat.toUInt64 <<< 32),
            (w 1 4).toNat.toUInt64 ||| ((w 1 5).toNat.toUInt64 <<< 32))) ∧
       (w 2 5 = 1 →
         let d := b2Table (w 1 3).toNat
         packTable (w 1 2).toNat = (d.w0, d.w1) ∧
         packTable ((w 1 2).toNat + 1) = (d.w2, d.w3) ∧
         packTable ((w 1 2).toNat + 2) = (d.w4, d.w5) ∧
         packTable ((w 1 2).toNat + 3) = (d.w6, d.w7)) ∧
       (w 2 6 = 1 → prog[u.pc]!.a1 < 4 ∧
         digest64LaneLimbs (b2Table (w 1 2).toNat) prog[u.pc]!.a1 = (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
       (w 2 7 = 1 →
         (prog[u.pc]!.a1 = 1 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2 ^ 32) ∧
           w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2 ^ 32)) ∨
         (prog[u.pc]!.a1 = 2 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 256) ∧
           w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 256)) ∨
         (prog[u.pc]!.a1 = 3 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2) ∧
           w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2))))))
  /-- `TAG_CPU_EXEC` bus balance: net flow is `+1` at `init`, `-1` at `halt`, `0` everywhere else! -/
  cpu_flow_init : edgeNetFlow (cpuRows.map fun e => (e.1, e.2.1)) CpuExecVertex.init = 1
  cpu_flow_halt : edgeNetFlow (cpuRows.map fun e => (e.1, e.2.1)) CpuExecVertex.halt = -1
  cpu_flow_mid  : ∀ x, x ≠ CpuExecVertex.init → x ≠ CpuExecVertex.halt →
    edgeNetFlow (cpuRows.map fun e => (e.1, e.2.1)) x = 0
  /-- Chronological offline RAM consistency (`TAG_MEM` + `s_Mem` init to `0`): along any valid
  step sequence `memHistory`, every `s_CpuMemExt` row with `cMemEn = 1` reads `fb` equal to the
  latest written value at `addr` (discharged by `mem_chain_step_sound`!). -/
  mem_consistent : ∀ (hist : List (CpuExecVertex × CpuExecVertex × MacroRow Goldilocks))
      (u v : CpuExecVertex) (w : MacroRow Goldilocks),
      (u, v, w) ∈ cpuRows →
      selCpuMemExt w = 1 →
      (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
      (∀ e ∈ hist, e ∈ cpuRows ∧ e.1.step < u.step) →
      (∀ s < u.step, ∃ e ∈ hist, e.1.step = s) →
      let memAt (a : Nat) : GoldilocksExt5 :=
        hist.foldl (fun acc e =>
          if selCpuMemExt e.2.2 == 1 && e.2.2 2 10 == 1 && (e.2.2 1 3 + e.2.2 1 19).toNat == a then
            e.1.e
          else acc) GoldilocksExt5.zero
      ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ = memAt (w 1 3 + w 1 19).toNat

private theorem vmStep_tape_congr {pubIo : PubIoMap} {memSize : Nat} {t1 t2 : VmTape}
    {ins : VmInstr} {st : VmState}
    (hs : t1.witScalar st.step = t2.witScalar st.step)
    (he : t1.witExt5 st.step = t2.witExt5 st.step)
    (hp : t1.packTable = t2.packTable) (hb : t1.b2Table = t2.b2Table) :
    vmStep pubIo memSize t1 ins st = vmStep pubIo memSize t2 ins st := by
  unfold vmStep; rw [hs, he, hp, hb]

private theorem vmStep_alu_pc_lt {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {ins : VmInstr} {st stNext : VmState}
    (hop : ins.op < 9) (hst : st.step < 2 ^ 24) (hpc : st.pc < pcHaltSentinel)
    (hvm : vmStep pubIo memSize tape ins st = some (Sum.inr stNext)) :
    stNext.pc < Goldilocks.order := by
  have hord65 : pcHaltSentinel + 1 < Goldilocks.order := by unfold pcHaltSentinel Goldilocks.order; omega
  unfold vmStep at hvm
  simp only [not_le.mpr hst, ↓reduceIte] at hvm
  have hop_cases : ins.op = 0 ∨ ins.op = 1 ∨ ins.op = 2 ∨ ins.op = 3 ∨
      ins.op = 4 ∨ ins.op = 5 ∨ ins.op = 6 ∨ ins.op = 7 ∨ ins.op = 8 := by omega
  rcases hop_cases with h | h | h | h | h | h | h | h | h
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm
      rcases (by omega : ins.a0 = 0 ∨ ins.a0 = 1 ∨ ins.a0 = 2 ∨ ins.a0 = 3) with h0 | h1 | h2 | h3
      · rw [h0]; simp only [VmState.setReg]; omega
      · rw [h1]; simp only [VmState.setReg]; omega
      · rw [h2]; simp only [VmState.setReg]; omega
      · rw [h3]; simp only [VmState.setReg]; omega
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; split
      · exact Goldilocks.toNat_lt_order _
      · omega
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; split
      · exact Goldilocks.toNat_lt_order _
      · omega
  · simp only [h] at hvm
    by_cases ha : (decide (ins.a0 ≥ 4) || decide (ins.a1 ≥ 2) || decide (ins.a2 ≥ 2)) = true <;>
      simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; split
      · exact Goldilocks.toNat_lt_order _
      · exact Goldilocks.toNat_lt_order _
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega

private theorem vmStep_memExt_pc {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {ins : VmInstr} {st stNext : VmState}
    (h10 : 10 ≤ ins.op) (h18 : ins.op < 18) (hst : st.step < 2 ^ 24)
    (hvm : vmStep pubIo memSize tape ins st = some (Sum.inr stNext)) :
    stNext.pc = st.pc + 1 := by
  unfold vmStep at hvm
  simp only [not_le.mpr hst, ↓reduceIte] at hvm
  have hop_cases : ins.op = 10 ∨ ins.op = 11 ∨ ins.op = 12 ∨ ins.op = 13 ∨
      ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16 ∨ ins.op = 17 := by omega
  rcases hop_cases with h | h | h | h | h | h | h | h
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · by_cases h2 : (st.r1.add ins.imm).toNat ≥ memSize <;> simp only [h2, ↓reduceIte] at hvm
      · cases hvm
      · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · by_cases h2 : (st.r1.add ins.imm).toNat ≥ memSize <;> simp only [h2, ↓reduceIte] at hvm
      · cases hvm
      · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · by_cases h2 : (st.r1.add ins.imm).toNat ≥ memSize <;> simp only [h2, ↓reduceIte] at hvm
      · cases hvm
      · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · by_cases h2 : (st.r1.add ins.imm).toNat ≥ memSize <;> simp only [h2, ↓reduceIte] at hvm
      · cases hvm
      · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · by_cases h2 : (st.r1.add ins.imm).toNat ≥ memSize <;> simp only [h2, ↓reduceIte] at hvm
      · cases hvm
      · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; rfl

private theorem vmStep_io_pc {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {ins : VmInstr} {st stNext : VmState}
    (h18 : 18 ≤ ins.op) (h26 : ins.op < 26) (hst : st.step < 2 ^ 24)
    (hvm : vmStep pubIo memSize tape ins st = some (Sum.inr stNext)) :
    stNext.pc = st.pc + 1 := by
  unfold vmStep at hvm
  simp only [not_le.mpr hst, ↓reduceIte] at hvm
  have hop_cases : ins.op = 18 ∨ ins.op = 19 ∨ ins.op = 20 ∨ ins.op = 21 ∨
      ins.op = 22 ∨ ins.op = 23 ∨ ins.op = 24 ∨ ins.op = 25 := by omega
  rcases hop_cases with h | h | h | h | h | h | h | h
  · simp only [h] at hvm
    cases hio : pubIo (st.r1.add ins.imm).toNat <;> rw [hio] at hvm
    · cases hvm
    · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    split at hvm
    · cases hvm
    · split at hvm
      · cases hvm
      · split at hvm
        · split at hvm
          · cases Option.some.inj hvm; rfl
          · cases hvm
        · split at hvm
          · cases Option.some.inj hvm; rfl
          · cases hvm
  · simp only [h] at hvm
    by_cases h1 : ins.a1 ≥ 2 <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · split at hvm
      · split at hvm
        · cases Option.some.inj hvm; rfl
        · cases hvm
      · split at hvm
        · cases Option.some.inj hvm; rfl
        · cases hvm
  · simp only [h] at hvm
    split at hvm
    · cases Option.some.inj hvm; rfl
    · cases hvm
  · simp only [h] at hvm
    split at hvm
    · cases hvm
    · split at hvm
      · cases Option.some.inj hvm; rfl
      · cases hvm
  · simp only [h] at hvm
    split at hvm
    · cases Option.some.inj hvm; rfl
    · cases hvm
  · simp only [h] at hvm
    by_cases h1 : ins.a1 ≥ 4 <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    match ha : ins.a1 with
    | 1 | 2 | 3 => simp only [ha] at hvm; cases Option.some.inj hvm; rfl
    | 0 | _ + 4 => simp only [ha] at hvm; cases hvm

private theorem microVm_step_alu {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {u v : CpuExecVertex} {w : MacroRow Goldilocks} {ins : VmInstr}
    {memCur memNext : Nat → GoldilocksExt5} {i : Nat}
    (hsAlu : selCpuAlu w = 1) (hAluR : ∀ r ∈ cpuAluResiduals w, r = Goldilocks.zero)
    (hi_step : u.step = i) (hst_lt : u.step < 2 ^ 24) (hpc_halt : u.pc < pcHaltSentinel)
    (hwSt : w 1 0 = Goldilocks.ofNat u.step) (hwPc : w 1 1 = Goldilocks.ofNat u.pc)
    (hwr0 : u.r0 = w 1 2) (hwr1 : u.r1 = w 1 3) (hwr2 : u.r2 = w 1 4) (hwr3 : u.r3 = w 1 5)
    (hwOp : Goldilocks.ofNat ins.op = w 1 15) (hwA0 : Goldilocks.ofNat ins.a0 = w 1 16)
    (hwA1 : w 1 17 = Goldilocks.ofNat ins.a1) (hwA2 : w 1 18 = Goldilocks.ofNat ins.a2)
    (hins_eq : ins = { op := ins.op, a0 := ins.a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 })
    (hop_lt256 : ins.op < 256) (ha0_lt256 : ins.a0 < 256) (ha1_lt : ins.a1 < 256) (ha2_lt : ins.a2 < 256)
    (hvPc_lt : v.pc < Goldilocks.order) (hvSt_lt : v.step < Goldilocks.order)
    (hwPcN : Goldilocks.ofNat v.pc = w 1 6) (hwr0N : w 1 7 = v.r0) (hwr1N : w 1 8 = v.r1)
    (hwr2N : w 1 9 = v.r2) (hwr3N : w 1 10 = v.r3) (hwStN : Goldilocks.ofNat v.step = w 1 11)
    (hue : u.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hve : v.e = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩)
    (hjmp : w 0 16 = 1 → ins.a1 < 2 ∧ ins.a2 < 2)
    (hmem_same : memNext = memCur)
    (htS : tape.witScalar u.step = w 1 7)
    (htE : tape.witExt5 u.step = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩) :
    let stCur : VmState :=
      { step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3, e := u.e, mem := memCur }
    vmStep pubIo memSize tape ins stCur = some (Sum.inl true) ∨
    (v.step = i + 1 ∧
     vmStep pubIo memSize tape ins stCur = some (Sum.inr
       { step := v.step, pc := v.pc, r0 := v.r0, r1 := v.r1, r2 := v.r2, r3 := v.r3, e := v.e, mem := memNext })) := by
  have hord256 : 256 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  obtain ⟨op, a0, hop_lt, ha0_lt, hwOp', hwA0', hstep_alu⟩ :=
    sCpuAlu_row_sound w hsAlu hAluR u.step u.pc hst_lt hpc_halt
      hwSt hwPc ins.a1 ins.a2 ha1_lt ha2_lt hwA1 hwA2 hjmp
      pubIo memSize memCur tape.packTable tape.b2Table
  have hop_eq : ins.op = op := gl_ofNat_inj_of_lt (by omega) (by omega) (hwOp.trans hwOp')
  have ha0_eq : ins.a0 = a0 := gl_ofNat_inj_of_lt (by omega) (by omega) (hwA0.trans hwA0')
  have hins_match : ins = { op, a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 } := by
    rw [hins_eq, hop_eq, ha0_eq]
  have hstCur_eq :
      ({ step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3, e := u.e, mem := memCur } : VmState) =
      { step := u.step, pc := u.pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem := memCur } := by
    rw [hwr0, hwr1, hwr2, hwr3, hue]
  rcases hstep_alu with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hhalt⟩ |
                        ⟨hop_lt9, hstInc, stNext, hvm, hstN_eq, hpcN_eq, hr0N_eq, hr1N_eq, hr2N_eq, hr3N_eq, heN_eq, hmemN_eq⟩
  · left; rw [hins_match, hstCur_eq]
    have htp := vmStep_tape_congr (pubIo := pubIo) (memSize := memSize)
        (t1 := tape)
        (t2 := { witScalar := fun _ => w 1 7,
                 witExt5 := fun _ => ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩,
                 packTable := tape.packTable, b2Table := tape.b2Table })
        (ins := { op, a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 })
        (st := { step := u.step, pc := u.pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
                 e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem := memCur })
        htS htE rfl rfl
    rw [htp]; exact hhalt
  · right
    have hvstep : v.step = i + 1 := by
      have := gl_ofNat_inj_of_lt hvSt_lt (by omega) (hwStN.trans hstInc); omega
    have hstNext_pc_lt : stNext.pc < Goldilocks.order := vmStep_alu_pc_lt hop_lt9 hst_lt hpc_halt hvm
    have hvpc : v.pc = stNext.pc := gl_ofNat_inj_of_lt hvPc_lt hstNext_pc_lt (hwPcN.trans hpcN_eq)
    refine ⟨hvstep, ?_⟩
    rw [hins_match, hstCur_eq]
    have htp := (vmStep_tape_congr (pubIo := pubIo) (memSize := memSize)
        (t1 := tape)
        (t2 := { witScalar := fun _ => w 1 7,
                 witExt5 := fun _ => ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩,
                 packTable := tape.packTable, b2Table := tape.b2Table })
        (ins := { op, a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 })
        (st := { step := u.step, pc := u.pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
                 e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem := memCur })
        htS htE rfl rfl).trans hvm
    rw [htp]; congr 2
    cases stNext
    dsimp only at hstN_eq hvpc hr0N_eq hr1N_eq hr2N_eq hr3N_eq heN_eq hmemN_eq
    rw [VmState.mk.injEq]
    exact ⟨by omega, hvpc.symm, hr0N_eq.symm.trans hwr0N, hr1N_eq.symm.trans hwr1N,
      hr2N_eq.symm.trans hwr2N, hr3N_eq.symm.trans hwr3N, heN_eq.trans hve.symm, hmemN_eq.trans hmem_same.symm⟩

private theorem microVm_step_io {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {u v : CpuExecVertex} {w : MacroRow Goldilocks} {ins : VmInstr}
    {memCur memNext : Nat → GoldilocksExt5} {i : Nat}
    (hsIo : selCpuIo w = 1) (hIoR : ∀ r ∈ cpuIoResiduals w, r = Goldilocks.zero)
    (hi_step : u.step = i) (hst_lt : u.step < 2 ^ 24) (hpc_halt : u.pc < pcHaltSentinel)
    (hwSt : w 1 0 = Goldilocks.ofNat u.step) (hwPc : w 1 1 = Goldilocks.ofNat u.pc)
    (hwr0 : u.r0 = w 1 2) (hwr1 : u.r1 = w 1 3) (hwr2 : u.r2 = w 1 4) (hwr3 : u.r3 = w 1 5)
    (hwOp : Goldilocks.ofNat ins.op = w 1 15) (hwA1 : w 1 17 = Goldilocks.ofNat ins.a1)
    (hins_eq : ins = { op := ins.op, a0 := ins.a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 })
    (hop_lt256 : ins.op < 256)
    (hvPc_lt : v.pc < Goldilocks.order) (hvSt_lt : v.step < Goldilocks.order)
    (hwPcN : Goldilocks.ofNat v.pc = w 1 6) (hwr0N : w 1 7 = v.r0) (hwr1N : w 1 8 = v.r1)
    (hwr2N : w 1 9 = v.r2) (hwr3N : w 1 10 = v.r3) (hwStN : Goldilocks.ofNat v.step = w 1 11)
    (hue : u.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hve : v.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hmem_same : memNext = memCur)
    (hioRpc :
      (w 2 0 = 1 → pubIo (w 1 3 + w 1 19).toNat = some (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
      (w 2 1 = 1 → ins.a1 < 2 ∧ (w 1 3).toNat < 2 ^ 32 ∧ (w 1 4).toNat < 2 ∧
        (ins.a1 = 1 → (w 1 5).toNat < numBlake2bDomains) ∧
        tape.b2Table (w 1 2).toNat =
          Blake2b.compress (if ins.a1 = 1 then blake2bDomainH0 (w 1 5).toNat else tape.b2Table (w 1 5).toNat)
            (packTableBlock tape.packTable (w 1 2).toNat)
            (w 1 3).toNat.toUInt64 0 (w 1 4 == Goldilocks.one)) ∧
      (w 2 2 = 1 → ins.a1 < 2 ∧
        tape.b2Table (w 1 2).toNat =
          (if ins.a1 = 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress).compressPair
            (tape.b2Table (w 1 3).toNat) (tape.b2Table (w 1 4).toNat)) ∧
      (w 2 3 = 1 → tape.packTable (w 1 2).toNat = ((w 1 3).toNat.toUInt64, (w 1 4).toNat.toUInt64)) ∧
      (w 2 4 = 1 → (w 1 2).toNat < 2 ^ 32 ∧ (w 1 3).toNat < 2 ^ 32 ∧
        (w 1 4).toNat < 2 ^ 32 ∧ (w 1 5).toNat < 2 ^ 32 ∧
        tape.packTable (w 0 0).toNat =
          ((w 1 2).toNat.toUInt64 ||| ((w 1 3).toNat.toUInt64 <<< 32),
           (w 1 4).toNat.toUInt64 ||| ((w 1 5).toNat.toUInt64 <<< 32))) ∧
      (w 2 5 = 1 →
        let d := tape.b2Table (w 1 3).toNat
        tape.packTable (w 1 2).toNat = (d.w0, d.w1) ∧
        tape.packTable ((w 1 2).toNat + 1) = (d.w2, d.w3) ∧
        tape.packTable ((w 1 2).toNat + 2) = (d.w4, d.w5) ∧
        tape.packTable ((w 1 2).toNat + 3) = (d.w6, d.w7)) ∧
      (w 2 6 = 1 → ins.a1 < 4 ∧
        digest64LaneLimbs (tape.b2Table (w 1 2).toNat) ins.a1 = (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
      (w 2 7 = 1 →
        (ins.a1 = 1 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2 ^ 32) ∧
                  w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2 ^ 32)) ∨
        (ins.a1 = 2 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 256) ∧
                  w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 256)) ∨
        (ins.a1 = 3 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2) ∧
                  w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2)))) :
    let stCur : VmState :=
      { step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3, e := u.e, mem := memCur }
    v.step = i + 1 ∧
    vmStep pubIo memSize tape ins stCur = some (Sum.inr
      { step := v.step, pc := v.pc, r0 := v.r0, r1 := v.r1, r2 := v.r2, r3 := v.r3, e := v.e, mem := memNext }) := by
  have hord256 : 256 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hord65 : pcHaltSentinel + 1 < Goldilocks.order := by unfold pcHaltSentinel Goldilocks.order; omega
  obtain ⟨op, hop18, hop26, hwOp', stNext, hvm, hstN_eq, hstInc, hpcN_eq,
    hr0N_eq, hr1N_eq, hr2N_eq, hr3N_eq, heN_eq, hmemN_eq⟩ :=
    sCpuIo_row_sound w hsIo hIoR u.step u.pc ins.a0 ins.a1 ins.a2 hst_lt
      hwSt hwPc hwA1 pubIo memSize memCur tape hioRpc
  have hop_eq : ins.op = op := gl_ofNat_inj_of_lt (by omega) (by omega) (hwOp.trans hwOp')
  have hins_match : ins = { op, a0 := ins.a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 } := by
    rw [hins_eq, hop_eq]
  have hstCur_eq :
      ({ step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3, e := u.e, mem := memCur } : VmState) =
      { step := u.step, pc := u.pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem := memCur } := by
    rw [hwr0, hwr1, hwr2, hwr3, hue]
  have hvstep : v.step = i + 1 := by
    have := gl_ofNat_inj_of_lt hvSt_lt (by omega) (hwStN.trans hstInc); omega
  have hpcNext_eq : stNext.pc = u.pc + 1 := vmStep_io_pc hop18 hop26 hst_lt hvm
  have hvpc : v.pc = stNext.pc := gl_ofNat_inj_of_lt hvPc_lt (by omega) (hwPcN.trans hpcN_eq)
  refine ⟨hvstep, ?_⟩
  rw [hins_match, hstCur_eq, hvm]; congr 2
  cases stNext
  dsimp only at hstN_eq hvpc hr0N_eq hr1N_eq hr2N_eq hr3N_eq heN_eq hmemN_eq
  rw [VmState.mk.injEq]
  exact ⟨by omega, hvpc.symm, hr0N_eq.symm.trans hwr0N, hr1N_eq.symm.trans hwr1N,
    hr2N_eq.symm.trans hwr2N, hr3N_eq.symm.trans hwr3N, heN_eq.trans hve.symm, hmemN_eq.trans hmem_same.symm⟩

private theorem microVm_step_memExt {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {u v : CpuExecVertex} {w : MacroRow Goldilocks} {ins : VmInstr}
    {memCur memNext : Nat → GoldilocksExt5} {i : Nat}
    (hsMe : selCpuMemExt w = 1) (hMeR : ∀ r ∈ cpuMemExtResiduals w, r = Goldilocks.zero)
    (hi_step : u.step = i) (hst_lt : u.step < 2 ^ 24) (hpc_halt : u.pc < pcHaltSentinel)
    (hwSt : w 1 0 = Goldilocks.ofNat u.step) (hwPc : w 1 1 = Goldilocks.ofNat u.pc)
    (hwr0 : u.r0 = w 1 2) (hwr1 : u.r1 = w 1 3) (hwr2 : u.r2 = w 1 4) (hwr3 : u.r3 = w 1 5)
    (hwOp : Goldilocks.ofNat ins.op = w 1 15) (hwA0 : Goldilocks.ofNat ins.a0 = w 1 16)
    (hwA1 : Goldilocks.ofNat ins.a1 = w 1 17)
    (hins_eq : ins = { op := ins.op, a0 := ins.a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 })
    (hop_lt256 : ins.op < 256) (ha0_lt256 : ins.a0 < 256) (ha1_lt : ins.a1 < 256)
    (hvPc_lt : v.pc < Goldilocks.order) (hvSt_lt : v.step < Goldilocks.order)
    (hwPcN : Goldilocks.ofNat v.pc = w 1 6) (hwr0N : w 1 7 = v.r0) (hwr1N : w 1 8 = v.r1)
    (hwr2N : w 1 9 = v.r2) (hwr3N : w 1 10 = v.r3) (hwStN : Goldilocks.ofNat v.step = w 1 11)
    (hue : u.e = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩)
    (hve : v.e = ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩)
    (hMemOk : (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
      (w 1 3 + w 1 19).toNat < memSize ∧
      memCur (w 1 3 + w 1 19).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩)
    (hDtOk : (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
      ∃ dt0 dt1 dt2 : Nat, dt0 < 256 ∧ dt1 < 256 ∧ dt2 < 256 ∧
        w 2 6 = Goldilocks.ofNat dt0 ∧ w 2 7 = Goldilocks.ofNat dt1 ∧ w 2 8 = Goldilocks.ofNat dt2 ∧
        (w 2 5).toNat ≤ 2 ^ 24)
    (hMemSucc : memNext = fun a =>
      if selCpuMemExt w == 1 && w 2 10 == 1 && (w 1 3 + w 1 19).toNat == a then u.e
      else memCur a) :
    let stCur : VmState :=
      { step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3, e := u.e, mem := memCur }
    v.step = i + 1 ∧
    vmStep pubIo memSize tape ins stCur = some (Sum.inr
      { step := v.step, pc := v.pc, r0 := v.r0, r1 := v.r1, r2 := v.r2, r3 := v.r3, e := v.e, mem := memNext }) := by
  have hord256 : 256 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hord65 : pcHaltSentinel + 1 < Goldilocks.order := by unfold pcHaltSentinel Goldilocks.order; omega
  obtain ⟨op, a0, a1, hop10, hop18, ha0_lt, ha1_lt2, hwOp', hwA0', hwA1', hme1_eq, _, stNext,
    hvm, hstN_eq, hstInc, hpcN_eq, hr0N_eq, hr1N_eq, hr2N_eq, hr3N_eq, heN_eq, hwr11, hne11⟩ :=
    sCpuMemExt_row_sound w hsMe hMeR u.step u.pc hst_lt hpc_halt
      hwSt hwPc ins.a2 pubIo memSize memCur hMemOk hDtOk tape
  have hop_eq : ins.op = op := gl_ofNat_inj_of_lt (by omega) (by omega) (hwOp.trans hwOp')
  have ha0_eq : ins.a0 = a0 := gl_ofNat_inj_of_lt (by omega) (by omega) (hwA0.trans hwA0')
  have ha1_eq : ins.a1 = a1 := gl_ofNat_inj_of_lt (by omega) (by omega) (hwA1.trans hwA1')
  have hins_match : ins = { op, a0, a1, a2 := ins.a2, imm := w 1 19 } := by
    rw [hins_eq, hop_eq, ha0_eq, ha1_eq]
  have hstCur_eq :
      ({ step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3, e := u.e, mem := memCur } : VmState) =
      { step := u.step, pc := u.pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, mem := memCur } := by
    rw [hwr0, hwr1, hwr2, hwr3, hue]
  have hvstep : v.step = i + 1 := by
    have := gl_ofNat_inj_of_lt hvSt_lt (by omega) (hwStN.trans hstInc); omega
  have hpcNext_eq : stNext.pc = u.pc + 1 := vmStep_memExt_pc hop10 hop18 hst_lt hvm
  have hvpc : v.pc = stNext.pc := gl_ofNat_inj_of_lt hvPc_lt (by omega) (hwPcN.trans hpcN_eq)
  have hmem_match : stNext.mem = memNext := by
    rw [hMemSucc]
    by_cases h11 : op = 11
    · rw [hwr11 h11]
      have hme1_1 : w 2 10 = 1 := by simp only [h11, ↓reduceIte] at hme1_eq; exact hme1_eq
      funext a; rw [hsMe, hme1_1, hue]
      have h1b : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
      by_cases ha : a = (w 1 3 + w 1 19).toNat
      · have hab1 : (a == (w 1 3 + w 1 19).toNat) = true := beq_iff_eq.mpr ha
        have hab2 : ((w 1 3 + w 1 19).toNat == a) = true := beq_iff_eq.mpr ha.symm
        simp only [h1b, Bool.true_and, hab1, hab2, ↓reduceIte]
      · simp only [h1b, Bool.true_and, beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha),
          Bool.false_eq_true, ↓reduceIte]
    · rw [hne11 h11]
      have hme1_0 : w 2 10 = 0 := by simp only [h11, ↓reduceIte] at hme1_eq; exact hme1_eq
      funext a
      have h0 : (w 2 10 == 1) = false := by
        rw [hme1_0]; exact beq_false_of_ne (Ne.symm gl_one_ne_zero)
      simp only [h0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hvstep, ?_⟩
  rw [hins_match, hstCur_eq, hvm]; congr 2
  cases stNext
  dsimp only at hstN_eq hvpc hr0N_eq hr1N_eq hr2N_eq hr3N_eq heN_eq hmem_match
  rw [VmState.mk.injEq]
  exact ⟨by omega, hvpc.symm, hr0N_eq.symm.trans hwr0N, hr1N_eq.symm.trans hwr1N,
    hr2N_eq.symm.trans hwr2N, hr3N_eq.symm.trans hwr3N, heN_eq.trans hve.symm, hmem_match⟩

private theorem microVm_run_from {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {path : List CpuExecVertex} {memAt : Nat → Nat → GoldilocksExt5}
    (hpc_ok : ∀ (i : Nat) (hi : i + 1 < path.length), path[i].pc < prog.size)
    (hpathLast : ∀ (hi : path.length - 1 < path.length),
      path[path.length - 1]'hi = CpuExecVertex.halt)
    (hstep_sim : ∀ (i : Nat) (hi : i + 1 < path.length),
      (∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) →
      let u := path[i]
      let stCur : VmState :=
        { step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3,
          e := u.e, mem := memAt i }
      vmStep pubIo memSize tape prog[u.pc]! stCur = some (Sum.inl true) ∨
      (path[i + 1].step = i + 1 ∧
       vmStep pubIo memSize tape prog[u.pc]! stCur = some (Sum.inr
         { step := path[i + 1].step, pc := path[i + 1].pc,
           r0 := path[i + 1].r0, r1 := path[i + 1].r1, r2 := path[i + 1].r2, r3 := path[i + 1].r3,
           e := path[i + 1].e, mem := memAt (i + 1) }))) :
    ∀ (rem i : Nat) (hi : i + 2 + rem = path.length),
      (∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) →
      runMicroVmFuel prog pubIo memSize tape (rem + 1)
        { step := (path[i]'(by omega)).step, pc := (path[i]'(by omega)).pc,
          r0 := (path[i]'(by omega)).r0, r1 := (path[i]'(by omega)).r1,
          r2 := (path[i]'(by omega)).r2, r3 := (path[i]'(by omega)).r3,
          e := (path[i]'(by omega)).e, mem := memAt i } = some true := by
  intro rem
  induction rem with
  | zero =>
    intro i hi hsteps
    have hpc_lt : (path[i]'(by omega)).pc < prog.size := hpc_ok i (by omega)
    have hget : prog[(path[i]'(by omega)).pc]? = some (prog[(path[i]'(by omega)).pc]!) := by
      rw [Array.getElem?_eq_getElem hpc_lt, getElem!_pos]
    rcases hstep_sim i (by omega) hsteps with hhalt | ⟨hst_nxt, _⟩
    · unfold runMicroVmFuel; rw [hget]; dsimp only; rw [hhalt]
    · exfalso
      have hidx : i + 1 = path.length - 1 := by omega
      have hl : (path[i + 1]'(by omega)).step = 0 := by
        have h1 : path[i + 1]'(by omega) = path[path.length - 1]'(by omega) := by congr 1
        rw [h1, hpathLast (by omega)]; rfl
      omega
  | succ rem ih =>
    intro i hi hsteps
    have hpc_lt : (path[i]'(by omega)).pc < prog.size := hpc_ok i (by omega)
    have hget : prog[(path[i]'(by omega)).pc]? = some (prog[(path[i]'(by omega)).pc]!) := by
      rw [Array.getElem?_eq_getElem hpc_lt, getElem!_pos]
    rcases hstep_sim i (by omega) hsteps with hhalt | ⟨hst_nxt, hnext⟩
    · unfold runMicroVmFuel; rw [hget]; dsimp only; rw [hhalt]
    · unfold runMicroVmFuel; rw [hget]; dsimp only; rw [hnext]; dsimp only
      exact ih (i + 1) (by omega) fun k hk =>
        if hki : k ≤ i then hsteps k hki else by
          have : k = i + 1 := by omega
          subst this; exact hst_nxt

private def microVmPrefix (path : List CpuExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) : List (CpuExecVertex × CpuExecVertex × MacroRow Goldilocks) :=
  (List.range i).map fun k =>
    (path.getD k CpuExecVertex.init, path.getD (k + 1) CpuExecVertex.halt, rowAt k)

private def microVmMemAfter (path : List CpuExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) (a : Nat) : GoldilocksExt5 :=
  (microVmPrefix path rowAt i).foldl (fun acc e =>
    if selCpuMemExt e.2.2 == 1 && e.2.2 2 10 == 1 && (e.2.2 1 3 + e.2.2 1 19).toNat == a then
      e.1.e
    else acc) GoldilocksExt5.zero

private theorem microVmMemAfter_zero (path : List CpuExecVertex) (rowAt : Nat → MacroRow Goldilocks) :
    microVmMemAfter path rowAt 0 = fun _ => GoldilocksExt5.zero := by
  funext a; rfl

private theorem microVmMemAfter_succ (path : List CpuExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) (hi : i < path.length) :
    microVmMemAfter path rowAt (i + 1) = fun a =>
      if selCpuMemExt (rowAt i) == 1 && (rowAt i) 2 10 == 1 &&
          ((rowAt i) 1 3 + (rowAt i) 1 19).toNat == a then
        path[i]'hi |>.e
      else microVmMemAfter path rowAt i a := by
  funext a
  have hpre : microVmPrefix path rowAt (i + 1) =
      microVmPrefix path rowAt i ++
        [(path.getD i CpuExecVertex.init, path.getD (i + 1) CpuExecVertex.halt, rowAt i)] := by
    unfold microVmPrefix
    rw [List.range_succ, List.map_append, List.map_singleton]
  unfold microVmMemAfter
  rw [hpre, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getD_eq_getElem path CpuExecVertex.init hi]

/-- **Master `CoreChipAir` v2 Soundness Theorem (`microVm_air_sound`):**
From ANY satisfying `CoreChipAirV2Trace prog pubIo cfg` (derived from `CoreChipAir` v2
polynomial constraints + `LogUp-GKR` bus balance + `BLAKE2b-512` ROM CR), there ALWAYS exists
a concrete witness tape `tape : VmTape` and finite step count `T : Nat` such that the executable
Micro-VM interpreter accepts:
`runMicroVm prog pubIo cfg.memSize (T + 1) tape = some true`! -/
theorem microVm_air_sound {prog : Array VmInstr} {pubIo : PubIoMap} {cfg : CoreProgramConfig}
    (T : CoreChipAirV2Trace prog pubIo cfg) :
    ∃ (tape : VmTape) (steps : Nat),
      runMicroVm prog pubIo cfg.memSize (steps + 1) tape = some true := by
  have hcfgLen : cfg.romLen < pcHaltSentinel := by
    have h := T.cfgValid
    unfold CoreProgramConfig.isValid at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  let edges := T.cpuRows.map fun e => (e.1, e.2.1)
  have hnosink : ∀ e ∈ edges, e.1 ≠ CpuExecVertex.halt := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hmem, rfl⟩
    have hpc := (T.cpuRows_valid _ hmem).1
    intro heq
    have hpc_eq : u.pc = pcHaltSentinel := congrArg CpuExecVertex.pc heq
    rw [T.progLenEq] at hpc; omega
  have hne : CpuExecVertex.init ≠ CpuExecVertex.halt := by
    intro h; have := congrArg CpuExecVertex.pc h
    dsimp [CpuExecVertex.init, CpuExecVertex.halt, pcHaltSentinel] at this; omega
  obtain ⟨path, hhead, hlast, hpath⟩ :=
    dag_flow_extract_path edges.length edges CpuExecVertex.init CpuExecVertex.halt
      (le_refl _) hne hnosink T.cpu_flow_init T.cpu_flow_halt T.cpu_flow_mid
  classical
  have hrow_ex : ∀ (i : Nat) (hi : i + 1 < path.length),
      ∃ w : MacroRow Goldilocks, (path[i], path[i + 1], w) ∈ T.cpuRows := by
    intro i hi
    rcases List.mem_map.mp (hpath i hi) with ⟨⟨u, v, w⟩, hmem, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨w, hmem⟩
  let rowAt (i : Nat) : MacroRow Goldilocks :=
    if hi : i + 1 < path.length then Classical.choose (hrow_ex i hi)
    else fun _ _ => 0
  have hrowAt_mem : ∀ (i : Nat) (hi : i + 1 < path.length),
      (path[i], path[i + 1], rowAt i) ∈ T.cpuRows := fun i hi => by
    simp only [rowAt, hi, ↓reduceDIte]
    exact Classical.choose_spec (hrow_ex i hi)
  let tape : VmTape :=
    { witScalar := fun s => (rowAt s) 1 7
      witExt5   := fun s => ⟨(rowAt s) 0 5, (rowAt s) 0 6, (rowAt s) 0 7, (rowAt s) 0 8, (rowAt s) 0 9⟩
      packTable := T.packTable
      b2Table   := T.b2Table }
  have hlen_ge2 : 2 ≤ path.length := by
    cases path with
    | nil => simp at hhead
    | cons p0 ps =>
      cases ps with
      | nil => exact absurd ((Option.some.inj hhead).symm.trans (Option.some.inj hlast)) hne
      | cons _ _ => simp
  have hpath0 : path[0]'(by omega) = CpuExecVertex.init := by
    cases path with
    | nil => simp at hhead
    | cons p0 ps => exact Option.some.inj hhead
  have hpathLast : ∀ (hi : path.length - 1 < path.length),
      path[path.length - 1]'hi = CpuExecVertex.halt := fun hi => by
    have h1 : path.getLast? = some (path[path.length - 1]'hi) := by
      rw [List.getLast?_eq_getElem?]; simp [List.getElem?_eq_getElem hi]
    exact Option.some.inj (h1.symm.trans hlast)
  have hstep_sim : ∀ (i : Nat) (hi : i + 1 < path.length),
      (∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) →
      let u := path[i]
      let stCur : VmState :=
        { step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3,
          e := u.e, mem := microVmMemAfter path rowAt i }
      vmStep pubIo cfg.memSize tape prog[u.pc]! stCur = some (Sum.inl true) ∨
      (path[i + 1].step = i + 1 ∧
       vmStep pubIo cfg.memSize tape prog[u.pc]! stCur = some (Sum.inr
         { step := path[i + 1].step, pc := path[i + 1].pc,
           r0 := path[i + 1].r0, r1 := path[i + 1].r1, r2 := path[i + 1].r2, r3 := path[i + 1].r3,
           e := path[i + 1].e, mem := microVmMemAfter path rowAt (i + 1) })) := by
    intro i hi hsteps
    have hmem_i := hrowAt_mem i hi
    obtain ⟨hpc_lt, hst_lt, _, hAluR, hMeR, hIoR, hwSt, hwPc, hwr0, hwr1, hwr2, hwr3,
      ⟨hwOp, hwA0, hwA1, hwA2, hwImm, hop_lt256, ha0_lt256, ha1_lt, ha2_lt⟩,
      hvPc_lt, hvSt_lt, hwPcN, hwr0N, hwr1N, hwr2N, hwr3N, hwStN, hchip⟩ := T.cpuRows_valid _ hmem_i
    have hi_step : path[i].step = i := hsteps i (le_refl i)
    have hpc_halt : path[i].pc < pcHaltSentinel := by rw [T.progLenEq] at hpc_lt; omega
    have hins_eq : prog[path[i].pc]! =
        { op := prog[path[i].pc]!.op, a0 := prog[path[i].pc]!.a0,
          a1 := prog[path[i].pc]!.a1, a2 := prog[path[i].pc]!.a2,
          imm := (rowAt i) 1 19 } := by
      cases h : prog[path[i].pc]!
      simp [h] at hwImm ⊢; exact hwImm.symm
    rcases hchip with ⟨hsAlu, hsMe0, _, hue, hve, hjmp⟩ |
                      ⟨hsMe, _, _, hue, hve, hmePre⟩ |
                      ⟨hsIo, _, hsMe0, hue, hve, hioRpc⟩
    · have hmem_same : microVmMemAfter path rowAt (i + 1) = microVmMemAfter path rowAt i := by
        rw [microVmMemAfter_succ path rowAt i (by omega)]
        funext a
        have h0 : (selCpuMemExt (rowAt i) == 1) = false := by
          rw [hsMe0]; exact beq_false_of_ne (Ne.symm gl_one_ne_zero)
        simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact microVm_step_alu hsAlu hAluR hi_step hst_lt hpc_halt hwSt hwPc hwr0.symm hwr1.symm hwr2.symm hwr3.symm
        hwOp.symm hwA0.symm hwA1 hwA2 hins_eq hop_lt256 ha0_lt256 ha1_lt ha2_lt
        hvPc_lt hvSt_lt hwPcN.symm hwr0N hwr1N hwr2N hwr3N hwStN.symm hue hve hjmp hmem_same
        (by dsimp only [tape]; rw [hi_step]) (by dsimp only [tape]; rw [hi_step])
    · right
      have hMemOk : ((rowAt i) 2 9 + (rowAt i) 2 10 + (rowAt i) 2 11 + (rowAt i) 2 12 + (rowAt i) 2 13 = 1) →
          ((rowAt i) 1 3 + (rowAt i) 1 19).toNat < cfg.memSize ∧
          microVmMemAfter path rowAt i ((rowAt i) 1 3 + (rowAt i) 1 19).toNat =
            ⟨(rowAt i) 0 5, (rowAt i) 0 6, (rowAt i) 0 7, (rowAt i) 0 8, (rowAt i) 0 9⟩ := fun hEn => by
        refine ⟨(hmePre hEn).1, ?_⟩
        exact (T.mem_consistent (microVmPrefix path rowAt i) path[i] path[i + 1] (rowAt i) hmem_i hsMe hEn
          (fun e he => by
            rcases List.mem_map.mp he with ⟨k, hk, rfl⟩
            have hk_lt : k < i := List.mem_range.mp hk
            have hk1 : k + 1 < path.length := by omega
            simp only [List.getD_eq_getElem _ _ (by omega : k < path.length),
              List.getD_eq_getElem _ _ hk1]
            exact ⟨hrowAt_mem k hk1, by rw [hsteps k (by omega), hi_step]; exact hk_lt⟩)
          (fun s hs => by
            have hs_lt : s < i := by omega
            have hs1 : s + 1 < path.length := by omega
            refine ⟨(path[s]'(by omega), path[s + 1]'hs1, rowAt s), ?_, hsteps s (by omega)⟩
            refine List.mem_map.mpr ⟨s, List.mem_range.mpr hs_lt, ?_⟩
            simp [List.getD, List.getElem?_eq_getElem (by omega : s < path.length),
              List.getElem?_eq_getElem hs1])).symm
      exact microVm_step_memExt hsMe hMeR hi_step hst_lt hpc_halt hwSt hwPc hwr0.symm hwr1.symm hwr2.symm hwr3.symm
        hwOp.symm hwA0.symm hwA1.symm hins_eq hop_lt256 ha0_lt256 ha1_lt
        hvPc_lt hvSt_lt hwPcN.symm hwr0N hwr1N hwr2N hwr3N hwStN.symm hue hve hMemOk
        (fun hEn => (hmePre hEn).2) (microVmMemAfter_succ path rowAt i (by omega))
    · right
      have hmem_same : microVmMemAfter path rowAt (i + 1) = microVmMemAfter path rowAt i := by
        rw [microVmMemAfter_succ path rowAt i (by omega)]
        funext a
        have h0 : (selCpuMemExt (rowAt i) == 1) = false := by
          rw [hsMe0]; exact beq_false_of_ne (Ne.symm gl_one_ne_zero)
        simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact microVm_step_io hsIo hIoR hi_step hst_lt hpc_halt hwSt hwPc hwr0.symm hwr1.symm hwr2.symm hwr3.symm
        hwOp.symm hwA1 hins_eq hop_lt256 hvPc_lt hvSt_lt hwPcN.symm hwr0N hwr1N hwr2N hwr3N hwStN.symm
        hue hve hmem_same hioRpc
  refine ⟨tape, path.length - 2, ?_⟩
  unfold runMicroVm
  have h0 := microVm_run_from (fun i hi => (T.cpuRows_valid _ (hrowAt_mem i hi)).1)
    hpathLast hstep_sim (path.length - 2) 0 (by omega) (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rw [hpath0]; rfl)
  have hst0 :
      ({ step := (path[0]'(by omega)).step, pc := (path[0]'(by omega)).pc,
         r0 := (path[0]'(by omega)).r0, r1 := (path[0]'(by omega)).r1,
         r2 := (path[0]'(by omega)).r2, r3 := (path[0]'(by omega)).r3,
         e := (path[0]'(by omega)).e, mem := microVmMemAfter path rowAt 0 } : VmState) = VmState.init := by
    rw [hpath0, microVmMemAfter_zero]
    have hz : (0 : Goldilocks) = Goldilocks.zero := rfl
    dsimp only [CpuExecVertex.init, VmState.init]
    rw [hz]
  rw [hst0] at h0
  exact h0

/-! ## 4. Generic Micro-VM Hoare-Logic Gadget Library (`ExecLeads`, `CodeAt`, `asm*`) -/

/-- Forward-execution Hoare triple for accepting Micro-VM runs (`runMicroVmFuel ... = some true`):
whenever execution starting at `st.pc = pc0` with precondition `P st` eventually accepts,
it MUST pass through `pc1` with postcondition `Q st st'` and remaining fuel `fuel'`. -/
def ExecLeads (prog : Array VmInstr) (pubIo : PubIoMap) (memSize : Nat) (tape : VmTape)
    (pc0 pc1 : Nat) (P : VmState → Prop) (Q : VmState → VmState → Prop) : Prop :=
  ∀ (fuel : Nat) (st : VmState),
    st.pc = pc0 → P st →
    runMicroVmFuel prog pubIo memSize tape fuel st = some true →
    ∃ (fuel' : Nat) (st' : VmState),
      st'.pc = pc1 ∧ Q st st' ∧
      runMicroVmFuel prog pubIo memSize tape fuel' st' = some true

theorem execLeads_trans {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {pc0 pc1 pc2 : Nat} {P0 P1 : VmState → Prop} {Q0 Q1 Q2 : VmState → VmState → Prop}
    (h1 : ExecLeads prog pubIo memSize tape pc0 pc1 P0 Q0)
    (hP1 : ∀ st0 st1, P0 st0 → Q0 st0 st1 → P1 st1)
    (h2 : ExecLeads prog pubIo memSize tape pc1 pc2 P1 Q1)
    (hQ2 : ∀ st0 st1 st2, P0 st0 → Q0 st0 st1 → Q1 st1 st2 → Q2 st0 st2) :
    ExecLeads prog pubIo memSize tape pc0 pc2 P0 Q2 := by
  intro fuel st0 hpc0 hP0 hrun0
  obtain ⟨f1, st1, hpc1, hQ0, hrun1⟩ := h1 fuel st0 hpc0 hP0 hrun0
  obtain ⟨f2, st2, hpc2, hQ1, hrun2⟩ := h2 f1 st1 hpc1 (hP1 st0 st1 hP0 hQ0) hrun1
  exact ⟨f2, st2, hpc2, hQ2 st0 st1 st2 hP0 hQ0 hQ1, hrun2⟩

/-- Fail-trap lemma: if `prog[failPc] = movi 0` and `prog[failPc + 1] = halt_accept`, then NO
accepting execution (`runMicroVmFuel = some true`) can EVER reach `st.pc = failPc`! -/
theorem failTrap_never_accepts {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {failPc : Nat}
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    {fuel : Nat} {st : VmState} (hpc : st.pc = failPc)
    (hrun : runMicroVmFuel prog pubIo memSize tape fuel st = some true) : False := by
  cases fuel with
  | zero => simp [runMicroVmFuel] at hrun
  | succ f =>
    simp only [runMicroVmFuel, hpc, hf0, insMoviNat, insMovi] at hrun
    by_cases hst : st.step ≥ 2 ^ 24
    · simp only [vmStep, hst, ↓reduceIte] at hrun; cases hrun
    · simp only [vmStep, hst, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 0 < 4)] at hrun
      cases f with
      | zero => simp [runMicroVmFuel] at hrun
      | succ f2 =>
        simp only [runMicroVmFuel, hpc, hf1] at hrun
        by_cases hst2 : st.step + 1 ≥ 2 ^ 24
        · simp only [vmStep, hst2, ↓reduceIte] at hrun; cases hrun
        · have hzero : ((Goldilocks.ofNat 0).mul st.r0).add
              (((Goldilocks.ofNat 0).mul (st.getReg 0)).add (Goldilocks.ofNat 0)) =
              Goldilocks.zero := by
            apply toZMod_injective
            simp [gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat, gl_toZMod_zero]
          have hne : (Goldilocks.zero == Goldilocks.one) = false := by decide
          simp only [vmStep, hst2, ↓reduceIte, opHaltAccept, hzero, hne] at hrun
          cases hrun

/-- Single-step extraction from an accepting `runMicroVmFuel` trace. -/
theorem step_of_accept {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {fuel : Nat} {st : VmState} {ins : VmInstr}
    (hget : prog[st.pc]? = some ins)
    (hrun : runMicroVmFuel prog pubIo memSize tape fuel st = some true) :
    st.step < 2 ^ 24 ∧
    (vmStep pubIo memSize tape ins st = some (Sum.inl true) ∨
     ∃ (f' : Nat) (st' : VmState),
       fuel = f' + 1 ∧
       vmStep pubIo memSize tape ins st = some (Sum.inr st') ∧
       runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
  cases fuel with
  | zero => simp [runMicroVmFuel] at hrun
  | succ f' =>
    simp only [runMicroVmFuel, hget] at hrun
    by_cases hst : st.step ≥ 2 ^ 24
    · simp only [vmStep, hst, ↓reduceIte] at hrun; cases hrun
    · refine ⟨Nat.lt_of_not_ge hst, ?_⟩
      cases hvm : vmStep pubIo memSize tape ins st with
      | none => simp [hvm] at hrun
      | some res =>
        cases res with
        | inl b =>
          simp only [hvm, Option.some.injEq] at hrun
          subst hrun; exact Or.inl rfl
        | inr st' =>
          simp only [hvm] at hrun
          exact Or.inr ⟨f', st', rfl, rfl, hrun⟩

/-- Helper: read one instruction from a contiguous list embedded inside `prog` at offset `base`. -/
def CodeAt (prog : Array VmInstr) (base : Nat) (code : List VmInstr) : Prop :=
  ∀ (k : Nat) (hk : k < code.length), prog[base + k]? = some code[k]

theorem codeAt_append_left {prog : Array VmInstr} {base : Nat} {a b : List VmInstr}
    (h : CodeAt prog base (a ++ b)) : CodeAt prog base a := by
  intro k hk
  have h1 := h k (by simp; omega)
  simpa [List.getElem_append_left hk] using h1

theorem codeAt_append_right {prog : Array VmInstr} {base : Nat} {a b : List VmInstr}
    (h : CodeAt prog base (a ++ b)) : CodeAt prog (base + a.length) b := by
  intro k hk
  have h1 := h (a.length + k) (by simp; omega)
  rw [← Nat.add_assoc] at h1
  simpa [List.getElem_append_right (Nat.le_add_right a.length k)] using h1

theorem codeAt_padRomTo8 (xs : List VmInstr) : CodeAt (padRomTo8 xs.toArray) 0 xs := by
  intro k hk
  have hsz : k < (padRomTo8 xs.toArray).size := by
    unfold padRomTo8; simp; omega
  rw [Nat.zero_add, Array.getElem?_eq_getElem hsz]
  unfold padRomTo8 at hsz ⊢
  dsimp only at hsz ⊢
  rw [Array.getElem_append_left (by simpa using hk)]
  simp

/-- Helper: `BNE r2 failPc` under `failTrap` forces `st.r0 = st.r2` and advances `pc → pc + 1`! -/
theorem exec_bne_eq_fail {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc failPc : Nat}
    (hins : prog[pc]? = some { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc })
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order) :
    ExecLeads prog pubIo memSize tape pc (pc + 1)
      (fun _ => True)
      (fun st0 st1 => st0.r0 = st0.r2 ∧
        st1 = { st0 with step := st0.step + 1, pc := pc + 1 }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst_lt, hcase⟩ := step_of_accept (hpc ▸ hins) hrun
  rcases hcase with hhalt | ⟨f', st', _, hvm, hrun'⟩
  · simp [vmStep, opBne] at hhalt
  · simp only [vmStep, not_le.mpr hst_lt, ↓reduceIte, opBne,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.getReg, Option.some.injEq, Sum.inr.injEq] at hvm
    by_cases hne : st.r0 != st.r2
    · exfalso
      simp only [hne, ↓reduceIte, gl_toNat_ofNat_of_lt hfail_lt] at hvm
      exact failTrap_never_accepts hf0 hf1 (by rw [← hvm]) hrun'
    · have heq : st.r0 = st.r2 := by simpa [bne_iff_ne] using hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hvm
      exact ⟨f', st', by rw [← hvm, hpc], ⟨heq, by rw [← hvm, hpc]⟩, hrun'⟩

/-- Helper: executing `asmAssertExt5Zero failPc` forces `st.e = GoldilocksExt5.zero`! -/
theorem exec_asmAssertExt5Zero {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc0 failPc : Nat}
    (hcode : CodeAt prog pc0 (asmAssertExt5Zero failPc))
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order) :
    ExecLeads prog pubIo memSize tape pc0 (pc0 + (asmAssertExt5Zero failPc).length)
      (fun _ => True)
      (fun st0 st1 => st0.e = GoldilocksExt5.zero ∧ st1.mem = st0.mem ∧ st1.r1 = st0.r1) := by
  intro fuel st0 hpc0 _ hrun0
  have hAs : asmAssertExt5Zero failPc =
      [ insMoviNat 0, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 0 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 1 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 2 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 3 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 4 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ] := rfl
  have hcode' : CodeAt prog pc0
      [ insMoviNat 0, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 0 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 1 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 2 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 3 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 4 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ] := by
    rwa [← hAs]
  have hlenAs : ([ insMoviNat 0, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 0 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 1 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 2 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 3 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 4 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ] : List VmInstr).length = 12 := rfl
  have hg0 : prog[pc0]? = some (insMoviNat 0) := by simpa using hcode' 0 (by rw [hlenAs]; decide)
  have hg1 : prog[pc0 + 1]? = some (insMovFromR0 2) := hcode' 1 (by rw [hlenAs]; decide)
  -- Step 0: `movi 0` (`r0 := 0`), Step 1: `mov_from_r0 2` (`r2 := 0`)
  obtain ⟨hst0, h0⟩ := step_of_accept (hpc0 ▸ hg0) hrun0
  rcases h0 with h | ⟨f1, st1, _, hvm1, hrun1⟩
  · simp [vmStep, insMoviNat, insMovi, opAddLin] at h
  have hst1 : st1 = { st0 with step := st0.step + 1, pc := pc0 + 1, r0 := 0 } := by
    simp only [vmStep, not_le.mpr hst0, ↓reduceIte, insMoviNat, insMovi, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), Option.some.injEq, Sum.inr.injEq] at hvm1
    have hr0z : ((Goldilocks.ofNat 0).mul st0.r0).add
        (((Goldilocks.ofNat 0).mul (st0.getReg 0)).add (Goldilocks.ofNat 0)) = 0 := by
      apply toZMod_injective
      rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul, toZMod_ofNat,
        Goldilocks.toZMod_zero]; push_cast; ring
    rw [← hvm1, hpc0, hr0z]
  subst hst1
  obtain ⟨hst1, h1⟩ := step_of_accept hg1 hrun1
  rcases h1 with h | ⟨f2, st2, _, hvm2, hrun2⟩
  · simp [vmStep, insMovFromR0, opMovFromR0] at h
  have hst2 : st2 = { st0 with step := st0.step + 2, pc := pc0 + 2, r0 := 0, r2 := 0 } := by
    simp only [vmStep, not_le.mpr hst1, ↓reduceIte, insMovFromR0, opMovFromR0,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hvm2
    rw [← hvm2]
  subst hst2
  -- Helper for each limb `k ∈ 0..4` (`pc0 + 2 + 2*k`: `EXT5_GET_LIMB k`, `BNE 2 failPc`)
  have hlimb : ∀ (k : Nat) (hk : k < 5) (f : Nat) (st : VmState),
      st.pc = pc0 + 2 + 2 * k → st.r2 = 0 → st.e = st0.e → st.mem = st0.mem → st.r1 = st0.r1 →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      ∃ (f' : Nat) (st' : VmState),
        ext5GetLimb st0.e k = 0 ∧
        st'.pc = pc0 + 2 + 2 * (k + 1) ∧ st'.r2 = 0 ∧ st'.e = st0.e ∧
        st'.mem = st0.mem ∧ st'.r1 = st0.r1 ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro k hk f st hpc hr2 he hmem hr1 hrun
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    have hgA : prog[pc0 + 2 + 2 * k]? = some { op := opExt5GetLimb, a0 := k } := by
      have h := hcode' (2 + 2 * k) (by rw [hlenAs]; omega)
      rw [Nat.add_assoc]; rcases hk' with rfl | rfl | rfl | rfl | rfl <;> exact h
    have hgB : prog[pc0 + 2 + 2 * k + 1]? = some { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } := by
      have h := hcode' (2 + 2 * k + 1) (by rw [hlenAs]; omega)
      have hass : pc0 + (2 + 2 * k + 1) = pc0 + 2 + 2 * k + 1 := by omega
      rw [← hass]; rcases hk' with rfl | rfl | rfl | rfl | rfl <;> exact h
    obtain ⟨hsts, hs⟩ := step_of_accept (hpc ▸ hgA) hrun
    rcases hs with h | ⟨fa, sta, _, hvma, hruna⟩
    · simp [vmStep, opExt5GetLimb] at h
    have hg0 : (decide (k ≥ 5) || decide (0 ≥ 2)) = false := by simp [not_le.mpr hk]
    simp only [vmStep, not_le.mpr hsts, ↓reduceIte, opExt5GetLimb, hg0, Bool.false_eq_true,
      Option.some.injEq, Sum.inr.injEq] at hvma
    obtain ⟨fb, stb, hpcb, ⟨heq0, hstb⟩, hrunb⟩ :=
      exec_bne_eq_fail hgB hf0 hf1 hfail_lt fa sta (by rw [← hvma, hpc]) trivial hruna
    refine ⟨fb, stb, ?_, by rw [hpcb]; omega, ?_, ?_, ?_, ?_, hrunb⟩
    · rw [← hvma] at heq0; simpa [he, hr2] using heq0
    · rw [hstb, ← hvma]; exact hr2
    · rw [hstb, ← hvma]; exact he
    · rw [hstb, ← hvma]; exact hmem
    · rw [hstb, ← hvma]; exact hr1
  obtain ⟨fa, sta, hc0, hpca, hr2a, hea, hmema, hr1a, hruna⟩ :=
    hlimb 0 (by decide) f2 { st0 with step := st0.step + 2, pc := pc0 + 2, r0 := 0, r2 := 0 }
      rfl rfl rfl rfl rfl hrun2
  obtain ⟨fb, stb, hc1, hpcb, hr2b, heb, hmemb, hr1b, hrunb⟩ := hlimb 1 (by decide) fa sta hpca hr2a hea hmema hr1a hruna
  obtain ⟨fc, stc, hc2, hpcc, hr2c, hec, hmemc, hr1c, hrunc⟩ := hlimb 2 (by decide) fb stb hpcb hr2b heb hmemb hr1b hrunb
  obtain ⟨fd, std, hc3, hpcd, hr2d, hed, hmemd, hr1d, hrund⟩ := hlimb 3 (by decide) fc stc hpcc hr2c hec hmemc hr1c hrunc
  obtain ⟨fe, ste, hc4, hpce, _, _, hmeme, hr1e, hrune⟩ := hlimb 4 (by decide) fd std hpcd hr2d hed hmemd hr1d hrund
  have he0 : st0.e = GoldilocksExt5.zero := by
    cases h : st0.e; simp only [h, ext5GetLimb] at hc0 hc1 hc2 hc3 hc4
    subst hc0; subst hc1; subst hc2; subst hc3; subst hc4; rfl
  exact ⟨fe, ste, by simpa [asmAssertExt5Zero] using hpce, ⟨he0, hmeme, hr1e⟩, hrune⟩

/-- Helper: executing `asmAssertExt5One failPc` forces `st.e = GoldilocksExt5.one`! -/
theorem exec_asmAssertExt5One {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc0 failPc : Nat}
    (hcode : CodeAt prog pc0 (asmAssertExt5One failPc))
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order) :
    ExecLeads prog pubIo memSize tape pc0 (pc0 + (asmAssertExt5One failPc).length)
      (fun _ => True)
      (fun st0 st1 => st0.e = GoldilocksExt5.one ∧ st1.mem = st0.mem ∧ st1.r1 = st0.r1) := by
  intro fuel st0 hpc0 _ hrun0
  have hAs : asmAssertExt5One failPc =
      [ insMoviNat 1, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 0 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        insMoviNat 0, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 1 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 2 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 3 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 4 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ] := rfl
  have hcode' : CodeAt prog pc0
      [ insMoviNat 1, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 0 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        insMoviNat 0, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 1 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 2 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 3 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 4 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ] := by
    rwa [← hAs]
  have hlenAs : ([ insMoviNat 1, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 0 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        insMoviNat 0, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 1 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 2 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 3 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 4 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ] : List VmInstr).length = 14 := rfl
  have hg0 : prog[pc0]? = some (insMoviNat 1) := by simpa using hcode' 0 (by rw [hlenAs]; decide)
  have hg1 : prog[pc0 + 1]? = some (insMovFromR0 2) := hcode' 1 (by rw [hlenAs]; decide)
  have hg2 : prog[pc0 + 2]? = some { op := opExt5GetLimb, a0 := 0 } := hcode' 2 (by rw [hlenAs]; decide)
  have hg3 : prog[pc0 + 3]? = some { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } := hcode' 3 (by rw [hlenAs]; decide)
  have hg4 : prog[pc0 + 4]? = some (insMoviNat 0) := hcode' 4 (by rw [hlenAs]; decide)
  have hg5 : prog[pc0 + 5]? = some (insMovFromR0 2) := hcode' 5 (by rw [hlenAs]; decide)
  -- `0: movi 1`, `1: mov_from_r0 2`, `2: get_limb 0`, `3: bne 2 failPc`
  obtain ⟨hst0, h0⟩ := step_of_accept (hpc0 ▸ hg0) hrun0
  rcases h0 with h | ⟨f1, st1, _, hvm1, hrun1⟩
  · simp [vmStep, insMoviNat, insMovi, opAddLin] at h
  have hst1 : st1 = { st0 with step := st0.step + 1, pc := pc0 + 1, r0 := 1 } := by
    simp only [vmStep, not_le.mpr hst0, ↓reduceIte, insMoviNat, insMovi, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), Option.some.injEq, Sum.inr.injEq] at hvm1
    have hr0o : ((Goldilocks.ofNat 0).mul st0.r0).add
        (((Goldilocks.ofNat 0).mul (st0.getReg 0)).add (Goldilocks.ofNat 1)) = 1 := by
      apply toZMod_injective
      rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul, toZMod_ofNat, toZMod_ofNat,
        Goldilocks.toZMod_one]; push_cast; ring
    rw [← hvm1, hpc0, hr0o]
  subst hst1
  obtain ⟨hst1, h1⟩ := step_of_accept hg1 hrun1
  rcases h1 with h | ⟨f2, st2, _, hvm2, hrun2⟩
  · simp [vmStep, insMovFromR0, opMovFromR0] at h
  have hst2 : st2 = { st0 with step := st0.step + 2, pc := pc0 + 2, r0 := 1, r2 := 1 } := by
    simp only [vmStep, not_le.mpr hst1, ↓reduceIte, insMovFromR0, opMovFromR0,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hvm2
    rw [← hvm2]
  subst hst2
  obtain ⟨hst2, h2⟩ := step_of_accept hg2 hrun2
  rcases h2 with h | ⟨f3, st3, _, hvm3, hrun3⟩
  · simp [vmStep, opExt5GetLimb] at h
  have hst3 : st3 = { st0 with step := st0.step + 3, pc := pc0 + 3, r0 := st0.e.c0, r2 := 1 } := by
    have hg00 : (decide (0 ≥ 5) || decide (0 ≥ 2)) = false := rfl
    simp only [vmStep, not_le.mpr hst2, ↓reduceIte, opExt5GetLimb, hg00, Bool.false_eq_true,
      ext5GetLimb, Option.some.injEq, Sum.inr.injEq] at hvm3
    rw [← hvm3]
  subst hst3
  obtain ⟨f4, st4, hpc4, ⟨hc0_eq, hst4⟩, hrun4⟩ :=
    exec_bne_eq_fail hg3 hf0 hf1 hfail_lt f3 _ rfl trivial hrun3
  subst hst4
  -- `4: movi 0`, `5: mov_from_r0 2`
  obtain ⟨hst4, h4⟩ := step_of_accept hg4 hrun4
  rcases h4 with h | ⟨f5, st5, _, hvm5, hrun5⟩
  · simp [vmStep, insMoviNat, insMovi, opAddLin] at h
  have hst5 : st5 = { st0 with step := st0.step + 5, pc := pc0 + 5, r0 := 0, r2 := 1 } := by
    simp only [vmStep, not_le.mpr hst4, ↓reduceIte, insMoviNat, insMovi, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), Option.some.injEq, Sum.inr.injEq] at hvm5
    have hr0z : ((Goldilocks.ofNat 0).mul st0.e.c0).add
        (((Goldilocks.ofNat 0).mul
          (({ st0 with step := st0.step + 4, pc := pc0 + 4, r0 := st0.e.c0, r2 := 1 } : VmState).getReg 0)).add
          (Goldilocks.ofNat 0)) = 0 := by
      apply toZMod_injective
      rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul, toZMod_ofNat,
        Goldilocks.toZMod_zero]; push_cast; ring
    rw [← hvm5, hr0z]
  subst hst5
  obtain ⟨hst5, h5⟩ := step_of_accept hg5 hrun5
  rcases h5 with h | ⟨f6, st6, _, hvm6, hrun6⟩
  · simp [vmStep, insMovFromR0, opMovFromR0] at h
  have hst6 : st6 = { st0 with step := st0.step + 6, pc := pc0 + 6, r0 := 0, r2 := 0 } := by
    simp only [vmStep, not_le.mpr hst5, ↓reduceIte, insMovFromR0, opMovFromR0,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hvm6
    rw [← hvm6]
  subst hst6
  have hlimb : ∀ (k : Nat) (hk : k < 4) (f : Nat) (st : VmState),
      st.pc = pc0 + 6 + 2 * k → st.r2 = 0 → st.e = st0.e → st.mem = st0.mem → st.r1 = st0.r1 →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      ∃ (f' : Nat) (st' : VmState),
        ext5GetLimb st0.e (k + 1) = 0 ∧
        st'.pc = pc0 + 6 + 2 * (k + 1) ∧ st'.r2 = 0 ∧ st'.e = st0.e ∧
        st'.mem = st0.mem ∧ st'.r1 = st0.r1 ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro k hk f st hpc hr2 he hmem hr1 hrun
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    have hgA : prog[pc0 + 6 + 2 * k]? = some { op := opExt5GetLimb, a0 := k + 1 } := by
      have h := hcode' (6 + 2 * k) (by rw [hlenAs]; omega)
      rw [Nat.add_assoc]; rcases hk' with rfl | rfl | rfl | rfl <;> exact h
    have hgB : prog[pc0 + 6 + 2 * k + 1]? = some { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } := by
      have h := hcode' (6 + 2 * k + 1) (by rw [hlenAs]; omega)
      have hass : pc0 + (6 + 2 * k + 1) = pc0 + 6 + 2 * k + 1 := by omega
      rw [← hass]; rcases hk' with rfl | rfl | rfl | rfl <;> exact h
    obtain ⟨hsts, hs⟩ := step_of_accept (hpc ▸ hgA) hrun
    rcases hs with h | ⟨fa, sta, _, hvma, hruna⟩
    · simp [vmStep, opExt5GetLimb] at h
    have hg0 : (decide (k + 1 ≥ 5) || decide (0 ≥ 2)) = false := by simp [not_le.mpr (by omega : k + 1 < 5)]
    simp only [vmStep, not_le.mpr hsts, ↓reduceIte, opExt5GetLimb, hg0, Bool.false_eq_true,
      Option.some.injEq, Sum.inr.injEq] at hvma
    obtain ⟨fb, stb, hpcb, ⟨heq0, hstb⟩, hrunb⟩ :=
      exec_bne_eq_fail hgB hf0 hf1 hfail_lt fa sta (by rw [← hvma, hpc]) trivial hruna
    refine ⟨fb, stb, ?_, by rw [hpcb]; omega, ?_, ?_, ?_, ?_, hrunb⟩
    · rw [← hvma] at heq0; simpa [he, hr2] using heq0
    · rw [hstb, ← hvma]; exact hr2
    · rw [hstb, ← hvma]; exact he
    · rw [hstb, ← hvma]; exact hmem
    · rw [hstb, ← hvma]; exact hr1
  obtain ⟨fa, sta, hc1, hpca, hr2a, hea, hmema, hr1a, hruna⟩ :=
    hlimb 0 (by decide) f6 { st0 with step := st0.step + 6, pc := pc0 + 6, r0 := 0, r2 := 0 }
      rfl rfl rfl rfl rfl hrun6
  obtain ⟨fb, stb, hc2, hpcb, hr2b, heb, hmemb, hr1b, hrunb⟩ := hlimb 1 (by decide) fa sta hpca hr2a hea hmema hr1a hruna
  obtain ⟨fc, stc, hc3, hpcc, hr2c, hec, hmemc, hr1c, hrunc⟩ := hlimb 2 (by decide) fb stb hpcb hr2b heb hmemb hr1b hrunb
  obtain ⟨fd, std, hc4, hpcd, _, _, hmemd, hr1d, hrund⟩ := hlimb 3 (by decide) fc stc hpcc hr2c hec hmemc hr1c hrunc
  have he1 : st0.e = GoldilocksExt5.one := by
    cases h : st0.e; simp only [h, ext5GetLimb] at hc0_eq hc1 hc2 hc3 hc4
    subst hc0_eq; subst hc1; subst hc2; subst hc3; subst hc4; rfl
  exact ⟨fd, std, by simpa [asmAssertExt5One] using hpcd, ⟨he1, hmemd, hr1d⟩, hrund⟩

/-- Helper: `Blake2b.hashWithInit` on any `ByteArray` of length `128 < bs.size ≤ 256` equals
the exact 2-block `Blake2b.compress` chain! -/
theorem blake2b_hashWithInit_two_blocks (h0 : Digest64) (bs : ByteArray)
    (hlo : 128 < bs.size) (hhi : bs.size ≤ 256) :
    Blake2b.hashWithInit h0 bs =
      Blake2b.compress
        (Blake2b.compress h0 (Blake2b.bytesBlock bs 0) 128 0 false)
        (Blake2b.bytesBlock bs 128) bs.size.toUInt64 0 true := by
  unfold Blake2b.hashWithInit Blake2b.hashBlocksFrom
  have hne0 : bs.size ≠ 0 := by omega
  have hfull : (bs.size - 1) / 128 = 1 := by omega
  have hfin : bs.size - 128 * 1 = bs.size - 128 := by omega
  simp only [hne0, ↓reduceIte, hfull, hfin, Blake2b.chainBlocks, Blake2b.addCounter]
  have h0128 : (0 : UInt64) + 128 = 128 := by decide
  have hlt1 : ¬ ((128 : UInt64) < 0) := by decide
  have hadd2 : (128 : UInt64) + (bs.size - 128).toUInt64 = bs.size.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    have h128 : (128 : UInt64).toNat = 128 := rfl
    rw [h128]; have : UInt64.size = 2 ^ 64 := rfl
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hlt2 : ¬ (bs.size.toUInt64 < 128) := by
    intro hlt
    have h1 : bs.size.toUInt64.toNat < (128 : UInt64).toNat := hlt
    rw [UInt64.toNat_ofNat'] at h1
    have h128 : (128 : UInt64).toNat = 128 := rfl
    have : UInt64.size = 2 ^ 64 := rfl
    rw [h128, Nat.mod_eq_of_lt (by omega)] at h1; omega
  simp only [h0128, hlt1, ↓reduceIte, hadd2, hlt2]

/-- Helper: `asmReadPubQuad ioIdx dst` reads `pubIo ioIdx = some (v0, v1, v2, v3)` and writes
`(v0, v1, v2, v3)` into `mem[dst .. dst+3]` (leaving `mem[a]` unchanged for `a ∉ {500, dst..dst+3}`!). -/
theorem exec_asmReadPubQuad {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc0 ioIdx dst : Nat}
    (hcode : CodeAt prog pc0 (asmReadPubQuad ioIdx dst))
    (hmemSz : 500 < memSize) (hdst : dst + 3 < memSize) (hdst500 : dst + 3 < 500)
    (hio : ioIdx < Goldilocks.order) :
    ExecLeads prog pubIo memSize tape pc0 (pc0 + (asmReadPubQuad ioIdx dst).length)
      (fun _ => True)
      (fun st0 st1 =>
        ∃ v0 v1 v2 v3 : Goldilocks,
          pubIo ioIdx = some (v0, v1, v2, v3) ∧
          st1.r1 = 0 ∧
          (st1.mem dst).c0 = v0 ∧ (st1.mem (dst + 1)).c0 = v1 ∧
          (st1.mem (dst + 2)).c0 = v2 ∧ (st1.mem (dst + 3)).c0 = v3 ∧
          ∀ a, a ≠ 500 → a ≠ dst → a ≠ dst + 1 → a ≠ dst + 2 → a ≠ dst + 3 →
            st1.mem a = st0.mem a) := by
  -- Helper: single non-branching `vmStep` advance
  have hstep1 : ∀ (k : Nat) (hk : k < (asmReadPubQuad ioIdx dst).length) (f : Nat) (st st' : VmState),
      st.pc = pc0 + k →
      (st.step < 2 ^ 24 → vmStep pubIo memSize tape ((asmReadPubQuad ioIdx dst)[k]'hk) st = some (Sum.inr st')) →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      ∃ f', runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro k hk f st st' hpc hvm hrun
    obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hcode k hk) hrun
    rcases hres with hh | ⟨f', s', _, hv, hr⟩
    · rw [hvm hst] at hh; simp at hh
    · rw [hvm hst] at hv; cases Option.some.inj hv; exact ⟨f', hr⟩
  have hmulX : ∀ (e : GoldilocksExt5) (x : Goldilocks), e.c4 = Goldilocks.zero →
      (e.mul ⟨Goldilocks.zero, Goldilocks.ofNat 1, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩).add
        (GoldilocksExt5.embed x) = ⟨x, e.c0, e.c1, e.c2, e.c3⟩ := by
    intro e x he4
    cases e with | mk c0 c1 c2 c3 c4 =>
      dsimp only at he4; subst he4
      have h1 : Goldilocks.ofNat 1 = Goldilocks.one := rfl
      rw [h1]
      unfold GoldilocksExt5.mul GoldilocksExt5.add GoldilocksExt5.embed
      have hmk : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Goldilocks,
          a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 → a4 = b4 →
          ({ c0 := a0, c1 := a1, c2 := a2, c3 := a3, c4 := a4 } : GoldilocksExt5) = ⟨b0, b1, b2, b3, b4⟩ :=
        fun _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => by subst h0; subst h1; subst h2; subst h3; subst h4; rfl
      apply hmk <;>
        (apply toZMod_injective; simp only [gl_toZMod_add, gl_toZMod_mul, gl_toZMod_zero, gl_toZMod_one]; ring)
  have hmul0 : ∀ (e : GoldilocksExt5) (x : Goldilocks),
      (e.mul ⟨Goldilocks.zero, Goldilocks.ofNat 0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩).add
        (GoldilocksExt5.embed x) = GoldilocksExt5.embed x := by
    intro e x
    apply toModel_injective
    have h0 : (⟨Goldilocks.zero, Goldilocks.ofNat 0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ :
        GoldilocksExt5) = GoldilocksExt5.zero := rfl
    rw [h0, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_zero, mul_zero, zero_add]
  have hmov0 : ∀ (r a : Goldilocks),
      ((Goldilocks.ofNat 0).mul r).add (((Goldilocks.ofNat 0).mul a).add (Goldilocks.ofNat 0)) = 0 := by
    intro r a; apply toZMod_injective
    rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul, toZMod_ofNat, Goldilocks.toZMod_zero]
    push_cast; ring
  have hmovTo : ∀ (r v : Goldilocks),
      ((Goldilocks.ofNat 0).mul r).add (((Goldilocks.ofNat 1).mul v).add Goldilocks.zero) = v := by
    intro r v; apply toZMod_injective
    rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul, toZMod_ofNat, toZMod_ofNat, gl_toZMod_zero]
    push_cast; ring
  have hadd0 : ∀ n : Nat, n < Goldilocks.order → ((0 : Goldilocks).add (Goldilocks.ofNat n)).toNat = n := by
    intro n hn
    have h : (0 : Goldilocks).add (Goldilocks.ofNat n) = Goldilocks.ofNat n :=
      toZMod_injective (by simp [gl_toZMod_add, Goldilocks.toZMod_zero])
    rw [h, gl_toNat_ofNat_of_lt hn]
  have hord500 : 500 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hordDst : dst + 3 < Goldilocks.order := by omega
  have hlenQ : (asmReadPubQuad ioIdx dst).length = 29 := rfl
  have h05 : ¬ (0 ≥ 5) := by decide
  have h02 : ¬ (0 ≥ 2) := by decide
  have h12 : ¬ (1 ≥ 2) := by decide
  intro fuel st0 hpc0 _ hrun0
  -- Steps 0..1: `r1 := 0`
  let st1 : VmState := { st0 with
    step := st0.step + 1, pc := pc0 + 1, r0 := 0 }
  obtain ⟨f1, hrun1⟩ := hstep1 0 (by rw [hlenQ]; decide) fuel st0 st1 hpc0
    (fun hst => by
      simp only [asmReadPubQuad, List.getElem_cons_zero, insMoviNat, insMovi, vmStep,
        not_le.mpr hst, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 0 < 4),
        st1, hpc0, hmov0]) hrun0
  let st2 : VmState := { st0 with
    step := st0.step + 2, pc := pc0 + 2, r0 := 0, r1 := 0 }
  obtain ⟨f2, hrun2⟩ := hstep1 1 (by rw [hlenQ]; decide) f1 st1 st2 rfl
    (fun hst => by
      dsimp only [st1] at hst
      simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, insMovFromR0,
        vmStep, not_le.mpr hst, ↓reduceIte, opMovFromR0, Nat.not_le.mpr (by decide : 1 < 4),
        VmState.setReg, st1, st2]) hrun1
  -- Step 2: `READ_PUB_IO ioIdx`
  have hg2 : prog[pc0 + 2]? = some { op := opReadPubIo, imm := Goldilocks.ofNat ioIdx } :=
    hcode 2 (by rw [hlenQ]; decide)
  obtain ⟨hst2, hres2⟩ := step_of_accept hg2 hrun2
  rcases hres2 with hh | ⟨f3, st3, _, hvm3, hrun3⟩
  · dsimp only [st2] at hst2
    simp only [vmStep, not_le.mpr hst2, ↓reduceIte, opReadPubIo, st2] at hh
    cases h : pubIo ((0 : Goldilocks).add (Goldilocks.ofNat ioIdx)).toNat <;> simp [h] at hh
  have hio_idx : ((0 : Goldilocks).add (Goldilocks.ofNat ioIdx)).toNat = ioIdx := hadd0 ioIdx hio
  dsimp only [st2] at hst2
  simp only [vmStep, not_le.mpr hst2, ↓reduceIte, opReadPubIo, hio_idx, st2] at hvm3
  cases hpio : pubIo ioIdx with
  | none => rw [hpio] at hvm3; cases hvm3
  | some quad =>
    rcases quad with ⟨v0, v1, v2, v3⟩
    simp only [hpio, Option.some.injEq, Sum.inr.injEq] at hvm3
    subst hvm3
    -- Steps 3..10: pack `[v3, v2, v1, v0, 0]` into `E`, set `r1 := 0`, store to `mem[500]`!
    let st4 : VmState := { st0 with
      step := st0.step + 4, pc := pc0 + 4, r0 := v0, r1 := v1, r2 := v2, r3 := v3,
      e := GoldilocksExt5.embed v0 }
    obtain ⟨f4, hrun4⟩ := hstep1 3 (by rw [hlenQ]; decide) f3 _ st4 rfl
      (fun hst => by
        dsimp only at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, vmStep,
          not_le.mpr hst, ↓reduceIte, opExt5MulXAddR0, h05, h02, decide_false, Bool.false_or,
          Bool.false_eq_true, hmul0, st4]) hrun3
    let st5 : VmState := { st0 with
      step := st0.step + 5, pc := pc0 + 5, r0 := v1, r1 := v1, r2 := v2, r3 := v3,
      e := GoldilocksExt5.embed v0 }
    obtain ⟨f5, hrun5⟩ := hstep1 4 (by rw [hlenQ]; decide) f4 st4 st5 rfl
      (fun hst => by
        dsimp only [st4] at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, insMovToR0,
          vmStep, not_le.mpr hst, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 1 < 4),
          VmState.getReg, st4, st5, hmovTo]) hrun4
    let st6 : VmState := { st0 with
      step := st0.step + 6, pc := pc0 + 6, r0 := v1, r1 := v1, r2 := v2, r3 := v3,
      e := ⟨v1, v0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ }
    obtain ⟨f6, hrun6⟩ := hstep1 5 (by rw [hlenQ]; decide) f5 st5 st6 rfl
      (fun hst => by
        dsimp only [st5] at hst
        have hmx := hmulX (GoldilocksExt5.embed v0) v1 rfl
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, vmStep,
          not_le.mpr hst, ↓reduceIte, opExt5MulXAddR0, h05, h12, decide_false, Bool.false_or,
          Bool.false_eq_true, st5, st6, hmx]
        rfl) hrun5
    let st7 : VmState := { st0 with
      step := st0.step + 7, pc := pc0 + 7, r0 := v2, r1 := v1, r2 := v2, r3 := v3,
      e := ⟨v1, v0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ }
    obtain ⟨f7, hrun7⟩ := hstep1 6 (by rw [hlenQ]; decide) f6 st6 st7 rfl
      (fun hst => by
        dsimp only [st6] at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, insMovToR0,
          vmStep, not_le.mpr hst, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 2 < 4),
          VmState.getReg, st6, st7, hmovTo]) hrun6
    let st8 : VmState := { st0 with
      step := st0.step + 8, pc := pc0 + 8, r0 := v2, r1 := v1, r2 := v2, r3 := v3,
      e := ⟨v2, v1, v0, Goldilocks.zero, Goldilocks.zero⟩ }
    obtain ⟨f8, hrun8⟩ := hstep1 7 (by rw [hlenQ]; decide) f7 st7 st8 rfl
      (fun hst => by
        dsimp only [st7] at hst
        have hmx := hmulX ⟨v1, v0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ v2 rfl
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, vmStep,
          not_le.mpr hst, ↓reduceIte, opExt5MulXAddR0, h05, h12, decide_false, Bool.false_or,
          Bool.false_eq_true, st7, st8, hmx]) hrun7
    let st9 : VmState := { st0 with
      step := st0.step + 9, pc := pc0 + 9, r0 := v3, r1 := v1, r2 := v2, r3 := v3,
      e := ⟨v2, v1, v0, Goldilocks.zero, Goldilocks.zero⟩ }
    obtain ⟨f9, hrun9⟩ := hstep1 8 (by rw [hlenQ]; decide) f8 st8 st9 rfl
      (fun hst => by
        dsimp only [st8] at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, insMovToR0,
          vmStep, not_le.mpr hst, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 3 < 4),
          VmState.getReg, st8, st9, hmovTo]) hrun8
    let st10 : VmState := { st0 with
      step := st0.step + 10, pc := pc0 + 10, r0 := v3, r1 := v1, r2 := v2, r3 := v3,
      e := ⟨v3, v2, v1, v0, Goldilocks.zero⟩ }
    obtain ⟨f10, hrun10⟩ := hstep1 9 (by rw [hlenQ]; decide) f9 st9 st10 rfl
      (fun hst => by
        dsimp only [st9] at hst
        have hmx := hmulX ⟨v2, v1, v0, Goldilocks.zero, Goldilocks.zero⟩ v3 rfl
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, vmStep,
          not_le.mpr hst, ↓reduceIte, opExt5MulXAddR0, h05, h12, decide_false, Bool.false_or,
          Bool.false_eq_true, st9, st10, hmx]) hrun9
    let st11 : VmState := { st0 with
      step := st0.step + 11, pc := pc0 + 11, r0 := 0, r1 := v1, r2 := v2, r3 := v3,
      e := ⟨v3, v2, v1, v0, Goldilocks.zero⟩ }
    obtain ⟨f11, hrun11⟩ := hstep1 10 (by rw [hlenQ]; decide) f10 st10 st11 rfl
      (fun hst => by
        dsimp only [st10] at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, insMoviNat, insMovi,
          vmStep, not_le.mpr hst, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 0 < 4),
          st10, st11, hmov0]) hrun10
    let st12 : VmState := { st0 with
      step := st0.step + 12, pc := pc0 + 12, r0 := 0, r1 := 0, r2 := v2, r3 := v3,
      e := ⟨v3, v2, v1, v0, Goldilocks.zero⟩ }
    obtain ⟨f12, hrun12⟩ := hstep1 11 (by rw [hlenQ]; decide) f11 st11 st12 rfl
      (fun hst => by
        dsimp only [st11] at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, insMovFromR0,
          vmStep, not_le.mpr hst, ↓reduceIte, opMovFromR0, Nat.not_le.mpr (by decide : 1 < 4),
          VmState.setReg, st11, st12]) hrun11
    let ePack : GoldilocksExt5 := ⟨v3, v2, v1, v0, Goldilocks.zero⟩
    let mem0 : Nat → GoldilocksExt5 := fun a => if a == 500 then ePack else st0.mem a
    let st13 : VmState := { st0 with
      step := st0.step + 13, pc := pc0 + 13, r0 := 0, r1 := 0, r2 := v2, r3 := v3,
      e := ePack, mem := mem0 }
    obtain ⟨f13, hrun13⟩ := hstep1 12 (by rw [hlenQ]; decide) f12 st12 st13 rfl
      (fun hst => by
        dsimp only [st12] at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, vmStep,
          not_le.mpr hst, ↓reduceIte, opStoreMem, h05, h02, decide_false, Bool.false_or,
          Bool.false_eq_true, hadd0 500 hord500, not_le.mpr hmemSz, mem0, ePack, st12, st13]) hrun12
    -- Helper to unpack limb `lIdx` of `mem[500]` into `mem[target]` (4 instructions at `baseOff`)
    have hunpack : ∀ (baseOff lIdx target : Nat) (hb : baseOff + 3 < (asmReadPubQuad ioIdx dst).length)
        (hl : lIdx < 5) (ht : target < memSize) (ht500 : target < 500)
        (f : Nat) (st : VmState),
        st.pc = pc0 + baseOff → st.r1 = 0 → st.mem 500 = ePack →
        (asmReadPubQuad ioIdx dst)[baseOff]'(by omega) = { op := opLoadMem, imm := Goldilocks.ofNat 500 } →
        (asmReadPubQuad ioIdx dst)[baseOff + 1]'(by omega) = { op := opExt5GetLimb, a0 := lIdx } →
        (asmReadPubQuad ioIdx dst)[baseOff + 2]'(by omega) = { op := opExt5MulXAddR0, a1 := 0 } →
        (asmReadPubQuad ioIdx dst)[baseOff + 3]'hb = { op := opStoreMem, imm := Goldilocks.ofNat target } →
        runMicroVmFuel prog pubIo memSize tape f st = some true →
        ∃ (f' : Nat) (st' : VmState),
          st'.pc = pc0 + (baseOff + 4) ∧ st'.r1 = 0 ∧
          st'.mem = (fun a => if a == target then GoldilocksExt5.embed (ext5GetLimb ePack lIdx) else st.mem a) ∧
          runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
      intro baseOff lIdx target hb hl ht ht500 f st hpc hr1 hm500 hi0 hi1 hi2 hi3 hrun
      have htg_ord : target < Goldilocks.order := by omega
      let sta : VmState := { st with
        step := st.step + 1, pc := pc0 + baseOff + 1, e := ePack, r0 := ePack.c0 }
      obtain ⟨fa, hruna⟩ := hstep1 baseOff (by omega) f st sta hpc
        (fun hst => by
          rw [hi0]
          simp only [vmStep, not_le.mpr hst, ↓reduceIte, opLoadMem,
            h05, h02, decide_false, Bool.false_or, Bool.false_eq_true,
            hr1, hadd0 500 hord500, not_le.mpr hmemSz, hm500, hpc, sta]) hrun
      let stb : VmState := { st with
        step := st.step + 2, pc := pc0 + baseOff + 2, e := ePack, r0 := ext5GetLimb ePack lIdx }
      obtain ⟨fb, hrunb⟩ := hstep1 (baseOff + 1) (by omega) fa sta stb
        (by dsimp only [sta]; omega)
        (fun hst => by
          dsimp only [sta] at hst
          rw [hi1]; have hg : (decide (lIdx ≥ 5) || decide (0 ≥ 2)) = false := by simp [not_le.mpr hl]
          simp only [vmStep, not_le.mpr hst, ↓reduceIte, opExt5GetLimb, hg, Bool.false_eq_true, sta, stb]) hruna
      let stc : VmState := { st with
        step := st.step + 3, pc := pc0 + baseOff + 3,
        e := GoldilocksExt5.embed (ext5GetLimb ePack lIdx), r0 := ext5GetLimb ePack lIdx }
      obtain ⟨fc, hrunc⟩ := hstep1 (baseOff + 2) (by omega) fb stb stc
        (by dsimp only [stb]; omega)
        (fun hst => by
          dsimp only [stb] at hst
          rw [hi2]
          simp only [vmStep, not_le.mpr hst, ↓reduceIte, opExt5MulXAddR0,
            h05, h02, decide_false, Bool.false_or, Bool.false_eq_true,
            hmul0, stb, stc]) hrunb
      let std : VmState := { st with
        step := st.step + 4, pc := pc0 + (baseOff + 4),
        e := GoldilocksExt5.embed (ext5GetLimb ePack lIdx), r0 := ext5GetLimb ePack lIdx,
        mem := fun a => if a == target then GoldilocksExt5.embed (ext5GetLimb ePack lIdx) else st.mem a }
      obtain ⟨fd, hrund⟩ := hstep1 (baseOff + 3) hb fc stc std
        (by dsimp only [stc]; omega)
        (fun hst => by
          dsimp only [stc] at hst
          rw [hi3]
          have hpc4 : pc0 + baseOff + 3 + 1 = pc0 + (baseOff + 4) := by omega
          simp only [vmStep, not_le.mpr hst, ↓reduceIte, opStoreMem,
            h05, h02, decide_false, Bool.false_or, Bool.false_eq_true,
            hr1, hadd0 target htg_ord, not_le.mpr ht, hpc4, stc, std]) hrunc
      exact ⟨fd, std, rfl, hr1, rfl, hrund⟩
    have hm0_500 : mem0 500 = ePack := by simp [mem0]
    obtain ⟨f17, st17, hpc17, hr1_17, hmem17, hrun17⟩ :=
      hunpack 13 3 dst (by rw [hlenQ]; decide) (by decide) (by omega) (by omega) f13 st13 rfl rfl hm0_500 rfl rfl rfl rfl hrun13
    have hm17_500 : st17.mem 500 = ePack := by rw [hmem17]; simp [beq_false_of_ne (by omega : 500 ≠ dst), st13, hm0_500]
    obtain ⟨f21, st21, hpc21, hr1_21, hmem21, hrun21⟩ :=
      hunpack 17 2 (dst + 1) (by rw [hlenQ]; decide) (by decide) (by omega) (by omega) f17 st17 hpc17 hr1_17 hm17_500 rfl rfl rfl rfl hrun17
    have hm21_500 : st21.mem 500 = ePack := by rw [hmem21]; simp [beq_false_of_ne (by omega : 500 ≠ dst + 1), hm17_500]
    obtain ⟨f25, st25, hpc25, hr1_25, hmem25, hrun25⟩ :=
      hunpack 21 1 (dst + 2) (by rw [hlenQ]; decide) (by decide) (by omega) (by omega) f21 st21 hpc21 hr1_21 hm21_500 rfl rfl rfl rfl hrun21
    have hm25_500 : st25.mem 500 = ePack := by rw [hmem25]; simp [beq_false_of_ne (by omega : 500 ≠ dst + 2), hm21_500]
    obtain ⟨f29, st29, hpc29, hr1_29, hmem29, hrun29⟩ :=
      hunpack 25 0 (dst + 3) (by rw [hlenQ]; decide) (by decide) (by omega) (by omega) f25 st25 hpc25 hr1_25 hm25_500 rfl rfl rfl rfl hrun25
    refine ⟨f29, st29, by simpa [asmReadPubQuad] using hpc29,
      ⟨v0, v1, v2, v3, rfl, hr1_29, ?_, ?_, ?_, ?_, ?_⟩, hrun29⟩
    · rw [hmem29, hmem25, hmem21, hmem17]
      simp [beq_false_of_ne (by omega : dst ≠ dst + 3), beq_false_of_ne (by omega : dst ≠ dst + 2),
        beq_false_of_ne (by omega : dst ≠ dst + 1), GoldilocksExt5.embed, ext5GetLimb, ePack]
    · rw [hmem29, hmem25, hmem21]
      simp [beq_false_of_ne (by omega : dst + 1 ≠ dst + 3), beq_false_of_ne (by omega : dst + 1 ≠ dst + 2),
        GoldilocksExt5.embed, ext5GetLimb, ePack]
    · rw [hmem29, hmem25]
      simp [beq_false_of_ne (by omega : dst + 2 ≠ dst + 3), GoldilocksExt5.embed, ext5GetLimb, ePack]
    · rw [hmem29]
      simp [GoldilocksExt5.embed, ext5GetLimb, ePack]
    · intro a ha500 ha0 ha1 ha2 ha3
      rw [hmem29, hmem25, hmem21, hmem17]
      simp [beq_false_of_ne ha3, beq_false_of_ne ha2, beq_false_of_ne ha1, beq_false_of_ne ha0,
        st13, mem0]
      exact fun h => absurd h ha500

/-- Helper: `asmReadPubDigest ioBase ramBase` reads `4` consecutive `TAG_PUB_IO` slots for a
`Digest64` `d` into RAM `[ramBase .. ramBase + 15]`! -/
theorem exec_asmReadPubDigest {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc0 ioBase ramBase : Nat} {d : Digest64}
    (hcode : CodeAt prog pc0 (asmReadPubDigest ioBase ramBase))
    (hmemSz : 500 < memSize) (hram : ramBase + 15 < 500)
    (hio : ioBase + 3 < Goldilocks.order)
    (hpub : ∀ k < 4, pubIo (ioBase + k) = some (digest64PairLimbs d k)) :
    ExecLeads prog pubIo memSize tape pc0 (pc0 + (asmReadPubDigest ioBase ramBase).length)
      (fun _ => True)
      (fun st0 st1 =>
        st1.r1 = 0 ∧
        (∀ w < 8,
          (st1.mem (ramBase + 2 * w)).c0 = Goldilocks.ofNat ((digest64Words d)[w]!.toNat % 2 ^ 32) ∧
          (st1.mem (ramBase + 2 * w + 1)).c0 = Goldilocks.ofNat ((digest64Words d)[w]!.toNat / 2 ^ 32)) ∧
        (∀ a, a ≠ 500 → (a < ramBase ∨ ramBase + 16 ≤ a) → st1.mem a = st0.mem a)) := by
  have hunroll : asmReadPubDigest ioBase ramBase =
      asmReadPubQuad (ioBase + 0) (ramBase + 0) ++
      asmReadPubQuad (ioBase + 1) (ramBase + 4) ++
      asmReadPubQuad (ioBase + 2) (ramBase + 8) ++
      asmReadPubQuad (ioBase + 3) (ramBase + 12) := by
    simp [asmReadPubDigest, List.range_succ]
  rw [hunroll] at hcode ⊢
  have hc0 := codeAt_append_left (codeAt_append_left (codeAt_append_left hcode))
  have hc1 := codeAt_append_right (codeAt_append_left (codeAt_append_left hcode))
  have hc2 := codeAt_append_right (codeAt_append_left hcode)
  have hc3 := codeAt_append_right hcode
  intro fuel st0 hpc0 _ hrun0
  obtain ⟨f1, st1, hpc1, ⟨a0, b0, c0, d0, hp0, _, hm00, hm01, hm02, hm03, hpres0⟩, hrun1⟩ :=
    exec_asmReadPubQuad hc0 hmemSz (by omega) (by omega) (by omega) fuel st0 hpc0 trivial hrun0
  obtain ⟨f2, st2, hpc2, ⟨a1, b1, c1, d1, hp1, _, hm10, hm11, hm12, hm13, hpres1⟩, hrun2⟩ :=
    exec_asmReadPubQuad hc1 hmemSz (by omega) (by omega) (by omega) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hpc3, ⟨a2, b2, c2, d2, hp2, _, hm20, hm21, hm22, hm23, hpres2⟩, hrun3⟩ :=
    exec_asmReadPubQuad hc2 hmemSz (by omega) (by omega) (by omega) f2 st2 (by simpa [List.length_append, Nat.add_assoc] using hpc2) trivial hrun2
  obtain ⟨f4, st4, hpc4, ⟨a3, b3, c3, d3, hp3, hr14, hm30, hm31, hm32, hm33, hpres3⟩, hrun4⟩ :=
    exec_asmReadPubQuad hc3 hmemSz (by omega) (by omega) (by omega) f3 st3 (by simpa [List.length_append, Nat.add_assoc] using hpc3) trivial hrun3
  have heq0 : (a0, b0, c0, d0) = digest64PairLimbs d 0 := Option.some.inj (hp0.symm.trans (hpub 0 (by decide)))
  have heq1 : (a1, b1, c1, d1) = digest64PairLimbs d 1 := Option.some.inj (hp1.symm.trans (hpub 1 (by decide)))
  have heq2 : (a2, b2, c2, d2) = digest64PairLimbs d 2 := Option.some.inj (hp2.symm.trans (hpub 2 (by decide)))
  have heq3 : (a3, b3, c3, d3) = digest64PairLimbs d 3 := Option.some.inj (hp3.symm.trans (hpub 3 (by decide)))
  simp only [digest64PairLimbs, Prod.mk.injEq] at heq0 heq1 heq2 heq3
  refine ⟨f4, st4, by simpa [List.length_append, Nat.add_assoc] using hpc4, ⟨hr14, ?_, ?_⟩, hrun4⟩
  · intro w hw
    have hw_c : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hw_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres1 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa [heq0.1, heq0.2.1, digest64Words] using And.intro hm00 hm01
    · rw [hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres1 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa [heq0.2.2.1, heq0.2.2.2, digest64Words] using And.intro hm02 hm03
    · rw [hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa [heq1.1, heq1.2.1, digest64Words] using And.intro hm10 hm11
    · rw [hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa [heq1.2.2.1, heq1.2.2.2, digest64Words] using And.intro hm12 hm13
    · rw [hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa [heq2.1, heq2.2.1, digest64Words] using And.intro hm20 hm21
    · rw [hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa [heq2.2.2.1, heq2.2.2.2, digest64Words] using And.intro hm22 hm23
    · simpa [heq3.1, heq3.2.1, digest64Words] using And.intro hm30 hm31
    · simpa [heq3.2.2.1, heq3.2.2.2, digest64Words] using And.intro hm32 hm33
  · intro a ha500 haOut
    rw [hpres3 a ha500 (by omega) (by omega) (by omega) (by omega),
        hpres2 a ha500 (by omega) (by omega) (by omega) (by omega),
        hpres1 a ha500 (by omega) (by omega) (by omega) (by omega),
        hpres0 a ha500 (by omega) (by omega) (by omega) (by omega)]

/-! ## 5. `WhirVerAir` (`§8`, Path I Locked `#1274`): Zero-ROM Hardwired FSM & Authenticated SSA DAG Soundness -/

private theorem gl_sum_fin7 (f : Fin 7 → Goldilocks) :
    ((List.finRange 7).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] from rfl]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_nil]
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, List.sum_nil]
  apply toZMod_injective
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; ring

private theorem gl_sum_fin14 (f : Fin 14 → Goldilocks) :
    ((List.finRange 14).map f).sum =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
      f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  rw [show List.finRange 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] from rfl]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  apply toZMod_injective
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; ring

private theorem gl_foldl_add_eq_sum {α : Type} (l : List α) (f : α → Goldilocks) (init : Goldilocks) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil =>
    rw [List.foldl_nil, List.map_nil, List.sum_nil]
    apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, add_zero]
  | cons a tl ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    apply toZMod_injective; simp only [Goldilocks.toZMod_add]; ring

private theorem gl_foldl_add_zero {α : Type} (l : List α) (f : α → Goldilocks) :
    l.foldl (fun acc x => acc + f x) (0 : Goldilocks) = (l.map f).sum := by
  rw [gl_foldl_add_eq_sum]
  apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add]

private theorem gl_sum_eq_single {n : Nat} (k0 : Fin n) (f : Fin n → Goldilocks)
    (h0 : ∀ j : Fin n, j ≠ k0 → f j = 0) :
    ((List.finRange n).map f).sum = f k0 := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      (l.map f).sum = if k0 ∈ l then f k0 else 0 := by
    intro l hnd
    induction l with
    | nil => rw [List.map_nil, List.sum_nil]; rfl
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, ih hnd.2]
      by_cases ha : a = k0
      · subst ha
        simp only [hnd.1, List.mem_cons_self, ↓reduceIte]
        apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, add_zero]
      · have hfa : f a = 0 := h0 a ha
        have hmem : (k0 ∈ a :: tl) ↔ (k0 ∈ tl) := by simp [Ne.symm ha]
        rw [hfa]
        by_cases ht : k0 ∈ tl
        · simp only [ht, hmem.mpr ht, ↓reduceIte]
          apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add]
        · simp only [ht, show ¬(k0 ∈ a :: tl) from fun h => ht (hmem.mp h), ↓reduceIte]
          apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add]
  have h := haux (List.finRange n) (List.nodup_finRange n)
  simpa [List.mem_finRange] using h

/-! ### 5.1 Flat 14-Way `s_T` Sub-Selector & `s_E` `inv_mode` Soundness (`§8.2` & `§8.4`) -/

/-- **Flat 14-Way `WhirVerAir` `s_T` Sub-Selector Soundness:**
Whenever `selT w = 1` and all `whirVerSubSelectorResiduals w` vanish over `Goldilocks`,
EITHER all 14 sub-selectors are `0` and `selWhirVerLut w = 1` (`s_Lut` row),
OR there exists a UNIQUE `k0 : Fin 14` with `selWhirVerSub w k0 = 1`, all `j ≠ k0` zero,
and `selWhirVerLut w = 0`. -/
theorem whirVerSubSelector_sound (w : MacroRow Goldilocks) (hsT : selT w = 1)
    (hres : ∀ r ∈ whirVerSubSelectorResiduals w, r = Goldilocks.zero) :
    ((∀ k : Fin 14, selWhirVerSub w k = 0) ∧ selWhirVerLut w = 1) ∨
    (∃ k0 : Fin 14, selWhirVerSub w k0 = 1 ∧
      (∀ j : Fin 14, j ≠ k0 → selWhirVerSub w j = 0) ∧
      selWhirVerLut w = 0) := by
  have hbool : ∀ k : Fin 14, selWhirVerSub w k = 0 ∨ selWhirVerSub w k = 1 := fun k => by
    have h0 : selT w * selWhirVerSub w k * (selWhirVerSub w k - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold whirVerSubSelectorResiduals
      exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsT (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hsumBool : selWhirVerSubSum w = 0 ∨ selWhirVerSubSum w = 1 := by
    have h0 : selT w * selWhirVerSubSum w * (selWhirVerSubSum w - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold whirVerSubSelectorResiduals
      exact List.mem_append_right _ List.mem_cons_self
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsT (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hsum_eq : ((List.finRange 14).map (selWhirVerSub w)).sum = selWhirVerSubSum w := by
    rw [gl_sum_fin14]; rfl
  rcases hsumBool with h0 | h1
  · left
    refine ⟨gl_bool_sum_zero (by decide) (selWhirVerSub w) hbool (hsum_eq.trans h0), ?_⟩
    unfold selWhirVerLut; rw [h0]
    apply toZMod_injective; rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_zero]
  · right
    obtain ⟨k0, hk0, hrest⟩ := gl_oneHot_unique (by decide) (selWhirVerSub w) hbool (hsum_eq.trans h1)
    refine ⟨k0, hk0, hrest, ?_⟩
    unfold selWhirVerLut; rw [h1]
    apply toZMod_injective; rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_self]

/-- **`WhirVerAir` `s_E = 1` (`Ext5ArithChip` + `inv_mode`) Soundness (`§8.4`):**
Whenever `selE w = 1` and all `ext5DagResiduals w` vanish over `Goldilocks`:
1. All 3 banks execute exact `GoldilocksExt5` FMA (`out_k = a_k * b_k + d_k`).
2. `inv_mode = ext5InvMode w ∈ {0, 1}`.
3. When `inv_mode = 1`, Bank 0 forces `d_0 = 0`, `out_0 = 1`, and **`a_0 * b_0 = 1`** (`a_0 ≠ 0`)! -/
theorem ext5DagResiduals_sound (w : MacroRow Goldilocks) (hsE : selE w = 1)
    (hres : ∀ r ∈ ext5DagResiduals w, r = Goldilocks.zero) :
    (∀ k : Fin 3, ext5OfCoords (ext5Out w k) =
      ext5OfCoords (ext5A w k) * ext5OfCoords (ext5B w k) + ext5OfCoords (ext5D w k)) ∧
    (ext5InvMode w = 0 ∨ ext5InvMode w = 1) ∧
    (ext5InvMode w = 1 →
      ext5OfCoords (ext5D w 0) = GoldilocksExt5.zero ∧
      ext5OfCoords (ext5Out w 0) = GoldilocksExt5.one ∧
      ext5OfCoords (ext5A w 0) * ext5OfCoords (ext5B w 0) = GoldilocksExt5.one) := by
  have hfma : ∀ k : Fin 3, ext5OfCoords (ext5Out w k) =
      ext5OfCoords (ext5A w k) * ext5OfCoords (ext5B w k) + ext5OfCoords (ext5D w k) := fun k => by
    apply ext5Fma_refines_mul_add
    intro r hr
    rw [← hsE] at hr
    refine hres r ?_
    unfold ext5DagResiduals
    fin_cases k
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have hinvBool : ext5InvMode w = 0 ∨ ext5InvMode w = 1 := by
    have h0 : selE w * ext5InvMode w * (ext5InvMode w - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold ext5DagResiduals
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsE (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  refine ⟨hfma, hinvBool, fun hinv1 => ?_⟩
  have hPair : ∀ r : Fin 5,
      ext5D w 0 r = Goldilocks.zero ∧
      ext5Out w 0 r = (if r.val == 0 then (1 : Goldilocks) else (0 : Goldilocks)) := fun r => by
    have hD : selE w * ext5InvMode w * ext5D w 0 r = Goldilocks.zero := by
      refine hres _ ?_
      unfold ext5DagResiduals
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_cons_self⟩)
    have hO : selE w * ext5InvMode w *
        (ext5Out w 0 r - if r.val == 0 then (1 : Goldilocks) else (0 : Goldilocks)) = Goldilocks.zero := by
      refine hres _ ?_
      unfold ext5DagResiduals
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have h1 : selE w * ext5InvMode w = 1 := by
      rw [hsE, hinv1]; apply toZMod_injective; simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_one]
    exact ⟨gl_mul_eq_zero_of_one h1 hD, gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 hO)⟩
  have hd0 : ext5OfCoords (ext5D w 0) = GoldilocksExt5.zero := by
    unfold ext5OfCoords GoldilocksExt5.zero
    rw [(hPair 0).1, (hPair 1).1, (hPair 2).1, (hPair 3).1, (hPair 4).1]
  have ho0 : ext5OfCoords (ext5Out w 0) = GoldilocksExt5.one := by
    unfold ext5OfCoords GoldilocksExt5.one
    rw [(hPair 0).2, (hPair 1).2, (hPair 2).2, (hPair 3).2, (hPair 4).2]; rfl
  have hmul1 : ext5OfCoords (ext5A w 0) * ext5OfCoords (ext5B w 0) = GoldilocksExt5.one := by
    have h0 := hfma 0
    rw [ho0, hd0] at h0
    apply toModel_injective
    have hm := congrArg GoldilocksExt5.toModel h0
    rw [GoldilocksExt5.toModel_add, ext5_toModel_zero, add_zero] at hm
    exact hm.symm
  exact ⟨hd0, ho0, hmul1⟩

/-! ### 5.2 `s_DagAuth` Domain Separation & Canonical `< p` Const Soundness (`§8.4`) -/

/-- **`s_DagAuth` Row Soundness (`§8.4`):**
Whenever `selDagAuth w = 1`, all `sDagAuthResiduals w` vanish, all 16 payload bytes `b[0..15]`
and index bytes `ib0, ib1` are valid bytes `< 256` (from `TAG_XOR`), `dag_blk < 2^13`, and
`(is_const = 0 → b[15] < 128)` (from leaf 13 `TAG_XOR(b[15], 128, b[15] + 128)`):
1. `dag_idx = ib0 + 256 * ib1 = 8 * dag_blk + slot` with `slot < 8`.
2. `is_const ∈ {0, 1}` is strictly domain-separated inside the hashed byte `b[15]` (`< 128` vs `255`!):
   - `is_const = 0` → `mult_c = 0 ∧ b[15] < 128` (zero forged consts on op rows!),
   - `is_const = 1` → `b[15] = 255` AND `c_val = lo32(b[0..7]) + 2^32 * hi32(b[0..7]) < Goldilocks.order`
     (canonical `< p`, zero field wraparound!). -/
theorem sDagAuth_row_sound (w : MacroRow Goldilocks) (hsDag : selDagAuth w = 1)
    (hres : ∀ r ∈ sDagAuthResiduals w, r = Goldilocks.zero)
    (ib0 ib1 blk : Nat) (hib0 : ib0 < 256) (hib1 : ib1 < 256) (hblk : blk < 2 ^ 13)
    (hwIb0 : w 0 1 = Goldilocks.ofNat ib0) (hwIb1 : w 0 2 = Goldilocks.ofNat ib1)
    (hwBlk : w 0 4 = Goldilocks.ofNat blk)
    (bv : Fin 16 → Nat) (hbv_lt : ∀ k : Fin 16, bv k < 256)
    (hwB : ∀ k : Fin 16, w 1 ⟨k.val, by omega⟩ = Goldilocks.ofNat (bv k))
    (hb15_op : w 0 9 = 0 → bv 15 < 128) :
    let dagIdx := ib0 + 256 * ib1
    let cLo := bv 0 + 256 * bv 1 + 65536 * bv 2 + 16777216 * bv 3
    let cHi := bv 4 + 256 * bv 5 + 65536 * bv 6 + 16777216 * bv 7
    let cVal := cLo + 2 ^ 32 * cHi
    w 0 0 = Goldilocks.ofNat dagIdx ∧
    (∃ slot : Nat, slot < 8 ∧ w 0 5 = Goldilocks.ofNat slot ∧ dagIdx = 8 * blk + slot) ∧
    (w 0 9 = 0 ∨ w 0 9 = 1) ∧
    (w 0 9 = 0 → w 0 10 = 0 ∧ bv 15 < 128) ∧
    (w 0 9 = 1 → bv 15 = 255 ∧ cVal < Goldilocks.order) := by
  have hmem : ∀ (i : Nat) (hi : i < 11), ((sDagAuthResiduals w)[i]'(by simp [sDagAuthResiduals]; omega)) = Goldilocks.zero :=
    fun i hi => hres _ (List.getElem_mem (by simp [sDagAuthResiduals]; omega))
  have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsDag (hmem 0 (by decide)))
  have h1 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsDag (hmem 1 (by decide)))
  have h2 := gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod (hmem 2 (by decide))
    simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have h3 := gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod (hmem 3 (by decide))
    simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have h4 := gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod (hmem 4 (by decide))
    simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have h5 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsDag (hmem 5 (by decide)))
  have h6 := gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod (hmem 6 (by decide))
    simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have h7 : ((1 : Goldilocks) - w 0 9) * w 0 10 = Goldilocks.zero :=
    gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod (hmem 7 (by decide))
      simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz))
  have h8 : w 0 9 * (w 1 15 - fieldOfNat 255) = Goldilocks.zero :=
    gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod (hmem 8 (by decide))
      simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz))
  have h9 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsDag (hmem 9 (by decide)))
  have h10 : lo32 (fun k : Fin 8 => w 1 ⟨k.val, by omega⟩) * (w 0 9 - w 0 12) = Goldilocks.zero :=
    gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod (hmem 10 (by decide))
      simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz))
  have hwIdx : w 0 0 = Goldilocks.ofNat (ib0 + 256 * ib1) := by
    apply toZMod_injective
    rw [h0, hwIb0, hwIb1, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat,
      toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    push_cast; ring
  have hbitNat : ∀ x : Goldilocks, x = 0 ∨ x = 1 → ∃ b : Nat, b < 2 ∧ x = Goldilocks.ofNat b := by
    intro x hx; rcases hx with rfl | rfl
    · exact ⟨0, by decide, toZMod_injective (by rw [Goldilocks.toZMod_zero, toZMod_ofNat, Nat.cast_zero])⟩
    · exact ⟨1, by decide, toZMod_injective (by rw [Goldilocks.toZMod_one, toZMod_ofNat, Nat.cast_one])⟩
  obtain ⟨b0, hb0, hwb0⟩ := hbitNat _ h2
  obtain ⟨b1, hb1, hwb1⟩ := hbitNat _ h3
  obtain ⟨b2, hb2, hwb2⟩ := hbitNat _ h4
  have hwSlot : w 0 5 = Goldilocks.ofNat (b0 + 2 * b1 + 4 * b2) := by
    apply toZMod_injective
    rw [h5, hwb0, hwb1, hwb2]
    simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat]
    push_cast; ring
  have hord65 : 65536 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hidxDecomp : ib0 + 256 * ib1 = 8 * blk + (b0 + 2 * b1 + 4 * b2) := by
    apply gl_ofNat_inj_of_lt (by omega) (by omega)
    rw [← hwIdx]
    apply toZMod_injective
    rw [h1, hwBlk, hwSlot]
    simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat]
    push_cast; ring
  refine ⟨hwIdx, ⟨b0 + 2 * b1 + 4 * b2, by omega, hwSlot, hidxDecomp⟩, h6, ?_, ?_⟩
  · intro hc0
    refine ⟨?_, hb15_op hc0⟩
    rw [hc0] at h7
    have h1m0 : (1 : Goldilocks) - 0 = 1 :=
      toZMod_injective (by rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_zero])
    exact gl_mul_eq_zero_of_one h1m0 h7
  · intro hc1
    have hb15_eq : bv 15 = 255 := by
      have h15 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hc1 h8)
      have h255 : (fieldOfNat 255 : Goldilocks) = Goldilocks.ofNat 255 :=
        toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat])
      have hw15 := hwB 15
      exact gl_ofNat_inj_of_lt (by have := hbv_lt 15; omega) (by omega) (hw15.symm.trans (h15.trans h255))
    refine ⟨hb15_eq, ?_⟩
    -- Prove canonical `< Goldilocks.order = 2^64 - 2^32 + 1`:
    -- Either `cHi < 2^32 - 1` (so `cVal < 2^64 - 2^32 < p`) or `cHi = 2^32 - 1` (so `chk = 0`, forcing `cLo = 0` → `cVal = 2^64 - 2^32 < p`)!
    have hcLo_lt : bv 0 + 256 * bv 1 + 65536 * bv 2 + 16777216 * bv 3 < 2 ^ 32 := by
      have := hbv_lt 0; have := hbv_lt 1; have := hbv_lt 2; have := hbv_lt 3; omega
    have hcHi_lt : bv 4 + 256 * bv 5 + 65536 * bv 6 + 16777216 * bv 7 < 2 ^ 32 := by
      have := hbv_lt 4; have := hbv_lt 5; have := hbv_lt 6; have := hbv_lt 7; omega
    have hB0 : w 1 ⟨(0 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 0) := hwB 0
    have hB1 : w 1 ⟨(1 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 1) := hwB 1
    have hB2 : w 1 ⟨(2 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 2) := hwB 2
    have hB3 : w 1 ⟨(3 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 3) := hwB 3
    have hB4 : w 1 ⟨(4 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 4) := hwB 4
    have hB5 : w 1 ⟨(5 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 5) := hwB 5
    have hB6 : w 1 ⟨(6 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 6) := hwB 6
    have hB7 : w 1 ⟨(7 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 7) := hwB 7
    have hlo_gl : lo32 (fun k : Fin 8 => w 1 ⟨k.val, by omega⟩) =
        Goldilocks.ofNat (bv 0 + 256 * bv 1 + 65536 * bv 2 + 16777216 * bv 3) := by
      unfold lo32; dsimp only; rw [hB0, hB1, hB2, hB3]
      apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat]
      push_cast; ring
    have hhi_gl : hi32 (fun k : Fin 8 => w 1 ⟨k.val, by omega⟩) =
        Goldilocks.ofNat (bv 4 + 256 * bv 5 + 65536 * bv 6 + 16777216 * bv 7) := by
      unfold hi32; dsimp only; rw [hB4, hB5, hB6, hB7]
      apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat]
      push_cast; ring
    by_cases hmax : bv 4 + 256 * bv 5 + 65536 * bv 6 + 16777216 * bv 7 = 0xFFFFFFFF
    · have hchk0 : w 0 12 = 0 := by
        apply toZMod_injective
        rw [← h9, hhi_gl, hmax, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
          toZMod_fieldOfNat, toZMod_ofNat, Goldilocks.toZMod_zero, sub_self, zero_mul]
      have hlo0 : lo32 (fun k : Fin 8 => w 1 ⟨k.val, by omega⟩) = 0 := by
        rw [hc1, hchk0] at h10
        have h1m0 : (1 : Goldilocks) - 0 = 1 :=
          toZMod_injective (by rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_zero])
        rw [h1m0] at h10
        apply toZMod_injective
        have hz := congrArg Goldilocks.toZMod h10
        rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, gl_toZMod_zero, mul_one] at hz
        exact hz.trans Goldilocks.toZMod_zero.symm
      have hlo_nat0 : bv 0 + 256 * bv 1 + 65536 * bv 2 + 16777216 * bv 3 = 0 := by
        have hp32 : 2 ^ 32 < Goldilocks.order := by unfold Goldilocks.order; omega
        apply gl_ofNat_inj_of_lt (by omega) (by omega)
        rw [← hlo_gl, hlo0]
        apply toZMod_injective; rw [Goldilocks.toZMod_zero, toZMod_ofNat, Nat.cast_zero]
      unfold Goldilocks.order; omega
    · unfold Goldilocks.order; omega

/-! ### 5.3 Exact Algebraic Soundness of ALL 4 `WhirVerAir` FSM Chips (`op = 0..38`) & `whirVerDMerkle` -/

/-- **`WhirVerAir` `d_merkle` (`W[3][12] = 1`) Mode Soundness:**
`m1 ∈ {0, 1}`, `m2 ∈ {0, 1}`, and `m1 * m2 = 0`, so `(m1, m2)` selects a unique mode
`m1 + 2 * m2 ∈ {0 (both internal), 1 (right sib), 2 (left sib)}`! -/
theorem whirVerDMerkleResiduals_sound (w : MacroRow Goldilocks)
    (hsDm : selT w * selWhirVerSub w ⟨10, by decide⟩ = 1)
    (hres : ∀ r ∈ whirVerDMerkleResiduals w, r = Goldilocks.zero) :
    (w 2 3 = 0 ∧ w 2 5 = 0) ∨ (w 2 3 = 1 ∧ w 2 5 = 0) ∨ (w 2 3 = 0 ∧ w 2 5 = 1) := by
  have h0 : selT w * selWhirVerSub w ⟨10, by decide⟩ * w 2 3 * (w 2 3 - 1) = Goldilocks.zero :=
    hres _ (by simp [whirVerDMerkleResiduals])
  have h1 : selT w * selWhirVerSub w ⟨10, by decide⟩ * w 2 5 * (w 2 5 - 1) = Goldilocks.zero :=
    hres _ (by simp [whirVerDMerkleResiduals])
  have h2 : selT w * selWhirVerSub w ⟨10, by decide⟩ * w 2 3 * w 2 5 = Goldilocks.zero :=
    hres _ (by simp [whirVerDMerkleResiduals])
  have hb1 : w 2 3 = 0 ∨ w 2 3 = 1 := gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDm (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hb2 : w 2 5 = 0 ∨ w 2 5 = 1 := gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDm (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod h1; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  rcases hb1 with h10 | h11 <;> rcases hb2 with h20 | h21
  · exact Or.inl ⟨h10, h20⟩
  · exact Or.inr (Or.inr ⟨h10, h21⟩)
  · exact Or.inr (Or.inl ⟨h11, h20⟩)
  · exfalso
    have hz := congrArg Goldilocks.toZMod h2
    rw [hsDm, h11, h21] at hz
    simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, gl_toZMod_zero] at hz

/-- **`s_FsmMathA` (`W[3][2] = 1`, `op = 0..6`, finalized `#1298`) Row Soundness:**
Refines every vanishing `s_FsmMathA` row directly to `fsmStep` for `opMLoadE`, `opMLoadY`,
`opMStoreE`, `opMLoadA0`, `opMLinMem`, `opMStoreImm`, and `opMRegLin` (`addr = p0 + p1 * a0`)! -/
theorem fsmMathA_row_sound (w : MacroRow Goldilocks) (hsMa : selFsmMathA w = 1)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hres : ∀ r ∈ fsmMathAResiduals w, r = Goldilocks.zero)
    (step st nxt : Nat) (hstep_lt : step < 2 ^ 24)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwSt : w 1 1 = Goldilocks.ofNat st)
    (hwNxt : w 3 1 = Goldilocks.ofNat nxt)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5)
    (hMemOk : (1 - w 1 2 = 1) →
      (w 1 18 + w 1 19 * w 1 5).toNat < memSize ∧
      mem (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩)
    (tape : FsmTape) :
    ∃ op : Nat, op < 7 ∧ w 1 17 = Goldilocks.ofNat op ∧
      let eCur : GoldilocksExt5 := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩
      let yCur : GoldilocksExt5 := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩
      let fo : GoldilocksExt5 := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
      let sCur : FsmState :=
        { step, st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6, e := eCur, y := yCur, mem }
      let entry : PhaseEntry := { op, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt }
      ∃ sNext : FsmState,
        fsmStep pubIo memSize tape entry sCur = some (Sum.inr sNext) ∧
        sNext.step = step + 1 ∧ sNext.st = nxt ∧
        w 1 7 = Goldilocks.ofNat (step + 1) ∧ w 1 8 = Goldilocks.ofNat nxt ∧
        w 1 10 = sNext.idx ∧ w 1 11 = sNext.j ∧ w 1 12 = sNext.a0 ∧ w 1 13 = sNext.a1 ∧
        (sNext.e = if op = 1 ∨ op = 3 ∨ op = 5 ∨ op = 6 then eCur else fo) ∧
        (sNext.y = if op = 1 then fo else yCur) ∧
        ((op = 2 ∨ op = 5) →
          w 2 16 + w 2 19 = 1 ∧
          sNext.mem = fun a => if a == (w 1 18 + w 1 19 * w 1 5).toNat then fo else mem a) ∧
        ((op ≠ 2 ∧ op ≠ 5) → w 2 16 + w 2 19 = 0 ∧ sNext.mem = mem) := by
  have _ := hwSt
  let oh : Fin 7 → Goldilocks := fun k =>
    match k.val with
    | 0 => w 2 14 | 1 => w 2 15 | 2 => w 2 16 | 3 => w 2 17
    | 4 => w 2 18 | 5 => w 2 19 | _ => w 1 2
  have hohBool : ∀ k : Fin 7, oh k = 0 ∨ oh k = 1 := fun k => by
    have h0 : selFsmMathA w * oh k * (oh k - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold fsmMathAResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMa (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hHdr : ∀ (i : Nat) (hi : i < 10),
      let ohSum := oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6
      let opVal := oh 1 + fieldOfNat 2 * oh 2 + fieldOfNat 3 * oh 3 +
        fieldOfNat 4 * oh 4 + fieldOfNat 5 * oh 5 + fieldOfNat 6 * oh 6
      let memEn := (1 : Goldilocks) - oh 6
      let keepA0 := oh 0 + oh 1 + oh 2 + oh 4 + oh 5
      ([ selFsmMathA w * (ohSum - 1),
         selFsmMathA w * (w 1 17 - opVal),
         selFsmMathA w * (w 1 7 - (w 1 0 + 1)),
         selFsmMathA w * (w 1 8 - w 3 1),
         selFsmMathA w * (w 1 10 - w 1 3),
         selFsmMathA w * (w 1 11 - w 1 4),
         selFsmMathA w * (w 1 13 - w 1 6),
         selFsmMathA w * memEn * ((w 1 0 - w 2 10) - (w 2 11 + fieldOfNat 256 * w 2 12 + fieldOfNat 65536 * w 2 13)),
         selFsmMathA w * keepA0 * (w 1 12 - w 1 5),
         selFsmMathA w * oh 3 * (w 1 12 - w 0 5) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_
    unfold fsmMathAResiduals
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.getElem_mem hi))))
  have hsum : ((List.finRange 7).map oh).sum = 1 := by
    rw [gl_sum_fin7]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 0 (by decide)))
  obtain ⟨kOp, hkOp1, hkOp0⟩ := gl_oneHot_unique (by decide) oh hohBool hsum
  have hoh_ev : ∀ k : Fin 7, oh k = if k = kOp then 1 else 0 := fun k => by
    by_cases h : k = kOp
    · subst h; simp [hkOp1]
    · simp [h, hkOp0 k h]
  have hwOp : w 1 17 = Goldilocks.ofNat kOp.val := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 1 (by decide)))
    rw [h0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]
    fin_cases kOp <;> decide
  have hstepN : w 1 7 = Goldilocks.ofNat (step + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 2 (by decide)))
    apply toZMod_injective
    rw [h, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hstN : w 1 8 = Goldilocks.ofNat nxt :=
    (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 3 (by decide)))).trans hwNxt
  have hidxN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 4 (by decide)))
  have hjN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 5 (by decide)))
  have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 6 (by decide)))
  have hFmaEq := ext5Fma_refines_mul_add _ _ _ _ hFma
  have hWire : ∀ (k : Fin 5) (i : Nat) (hi : i < 6),
      let faZero := oh 0 + oh 1 + oh 2 + oh 3 + oh 5
      let fdE := oh 2 + oh 4
      let fdFb := oh 0 + oh 1
      let p2K : Goldilocks := if k.val == 0 then w 3 0 else 0
      ([ selFsmMathA w * faZero * w 0 ⟨k.val, by omega⟩,
         selFsmMathA w * oh 4 * (w 0 ⟨k.val, by omega⟩ - p2K),
         selFsmMathA w * fdFb * (w 0 ⟨10 + k.val, by omega⟩ - w 0 ⟨5 + k.val, by omega⟩),
         selFsmMathA w * fdE * (w 0 ⟨10 + k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selFsmMathA w * oh 3 * w 0 ⟨10 + k.val, by omega⟩,
         selFsmMathA w * oh 5 * (w 0 ⟨10 + k.val, by omega⟩ - p2K) ][i]'hi) = Goldilocks.zero := fun k i hi => by
    refine hres _ ?_
    unfold fsmMathAResiduals
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.getElem_mem hi⟩)))
  have haddr_eq : (w 1 18).add ((w 1 19).mul (w 1 5)) = w 1 18 + w 1 19 * w 1 5 := rfl
  refine ⟨kOp.val, kOp.isLt, hwOp, ?_⟩
  have hmem_en_of : kOp.val < 6 → (1 : Goldilocks) - oh 6 = 1 := fun hlt => by
    have h60 : oh 6 = 0 := hkOp0 6 (fun h => by subst h; omega)
    rw [h60]; apply toZMod_injective; rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_zero]
  have ha0Keep_of : (kOp.val = 0 ∨ kOp.val = 1 ∨ kOp.val = 2 ∨ kOp.val = 4 ∨ kOp.val = 5) →
      w 1 12 = w 1 5 := fun hmem => by
    have hs : selFsmMathA w * (oh 0 + oh 1 + oh 2 + oh 4 + oh 5) = 1 := by
      rw [hsMa, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 4, hoh_ev 5]
      fin_cases kOp <;> simp at hmem ⊢ <;> decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hHdr 8 (by decide)))
  have hfaZero_of : (kOp.val = 0 ∨ kOp.val = 1 ∨ kOp.val = 2 ∨ kOp.val = 3 ∨ kOp.val = 5) →
      ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = GoldilocksExt5.zero := fun hmem => by
    have hs : selFsmMathA w * (oh 0 + oh 1 + oh 2 + oh 3 + oh 5) = 1 := by
      rw [hsMa, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 5]
      fin_cases kOp <;> simp at hmem ⊢ <;> decide
    have hc : ∀ k : Fin 5, w 0 ⟨k.val, by omega⟩ = 0 := fun k => gl_mul_eq_zero_of_one hs (hWire k 0 (by decide))
    unfold ext5OfCoords GoldilocksExt5.zero; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
  have hfdFb_of : kOp.val < 2 →
      ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) := fun hlt => by
    have hs : selFsmMathA w * (oh 0 + oh 1) = 1 := by
      rw [hsMa, hoh_ev 0, hoh_ev 1]; fin_cases kOp <;> simp at hlt ⊢ <;> decide
    have hc : ∀ k : Fin 5, w 0 ⟨10 + k.val, by omega⟩ = w 0 ⟨5 + k.val, by omega⟩ :=
      fun k => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hWire k 2 (by decide)))
    unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]
  have hfdE_of : (kOp.val = 2 ∨ kOp.val = 4) →
      ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := fun hc_ => by
    have hs : selFsmMathA w * (oh 2 + oh 4) = 1 := by
      rw [hsMa, hoh_ev 2, hoh_ev 4]; fin_cases kOp <;> simp at hc_ ⊢ <;> decide
    have hc : ∀ k : Fin 5, w 0 ⟨10 + k.val, by omega⟩ = w 2 ⟨k.val, by omega⟩ :=
      fun k => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hWire k 3 (by decide)))
    unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
  have hwr0_of : kOp.val ≠ 2 → kOp.val ≠ 5 → w 2 16 + w 2 19 = 0 := fun h2 h5 => by
    change oh 2 + oh 5 = 0
    rw [hkOp0 2 (fun h => h2 (congrArg Fin.val h).symm), hkOp0 5 (fun h => h5 (congrArg Fin.val h).symm)]
    decide
  fin_cases kOp
  · -- `op = 0`: `OP_M_LOAD_E`
    have ⟨hAddrLt, hMemEq⟩ := hMemOk (hmem_en_of (by decide))
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        mem (w 1 18 + w 1 19 * w 1 5).toNat := by
      have hf := hFmaEq; rw [hfaZero_of (by decide), hfdFb_of (by decide)] at hf
      rw [hMemEq]; apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5OfCoords] using hm
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := mem (w 1 18 + w 1 19 * w 1 5).toNat, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0Keep_of (by decide), ha1N,
      by simp only [show ¬(0 = 1 ∨ 0 = 3 ∨ 0 = 5 ∨ 0 = 6) from by decide, ↓reduceIte]; exact hfoEq.symm,
      by simp, fun h => absurd h (by decide), fun _ => ⟨hwr0_of (by decide) (by decide), rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, beq_self_eq_true, haddr_eq, not_le.mpr hAddrLt]
  · -- `op = 1`: `OP_M_LOAD_Y`
    have ⟨hAddrLt, hMemEq⟩ := hMemOk (hmem_en_of (by decide))
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        mem (w 1 18 + w 1 19 * w 1 5).toNat := by
      have hf := hFmaEq; rw [hfaZero_of (by decide), hfdFb_of (by decide)] at hf
      rw [hMemEq]; apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5OfCoords] using hm
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := mem (w 1 18 + w 1 19 * w 1 5).toNat, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0Keep_of (by decide), ha1N,
      by simp, by simp only [↓reduceIte]; exact hfoEq.symm,
      fun h => absurd h (by decide), fun _ => ⟨hwr0_of (by decide) (by decide), rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, beq_self_eq_true,
      show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt]
  · -- `op = 2`: `OP_M_STORE_E`
    have ⟨hAddrLt, _⟩ := hMemOk (hmem_en_of (by decide))
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hf := hFmaEq; rw [hfaZero_of (by decide), hfdE_of (Or.inl rfl)] at hf
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5OfCoords] using hm
    have hwr1 : w 2 16 + w 2 19 = 1 := by change oh 2 + oh 5 = 1; rw [hoh_ev 2, hoh_ev 5]; decide
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩,
              mem := fun a => if a == (w 1 18 + w 1 19 * w 1 5).toNat then ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ else mem a },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0Keep_of (by decide), ha1N,
      by simp only [show ¬(2 = 1 ∨ 2 = 3 ∨ 2 = 5 ∨ 2 = 6) from by decide, ↓reduceIte]; exact hfoEq.symm,
      by simp, fun _ => ⟨hwr1, by rw [hfoEq]⟩, fun h => absurd rfl h.1⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, beq_self_eq_true,
      show ((2 : Nat) == 0) = false from rfl, show ((2 : Nat) == 1) = false from rfl,
      Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt]
  · -- `op = 3`: `OP_M_LOAD_A0`
    have ⟨hAddrLt, hMemEq⟩ := hMemOk (hmem_en_of (by decide))
    have hs3 : selFsmMathA w * oh 3 = 1 := by rw [hsMa, hoh_ev 3]; exact gl_mul_one_one
    have ha0N : w 1 12 = (mem (w 1 18 + w 1 19 * w 1 5).toNat).c0 := by
      rw [hMemEq]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs3 (hHdr 9 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4,
              a0 := (mem (w 1 18 + w 1 19 * w 1 5).toNat).c0, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0N, ha1N,
      by simp, by simp, fun h => absurd h (by decide), fun _ => ⟨hwr0_of (by decide) (by decide), rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      beq_self_eq_true, show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 1) = false from rfl,
      show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt]
  · -- `op = 4`: `OP_M_LIN_MEM` (`E' = E + p2 * MEM[addr]`)
    have ⟨hAddrLt, hMemEq⟩ := hMemOk (hmem_en_of (by decide))
    have hs4 : selFsmMathA w * oh 4 = 1 := by rw [hsMa, hoh_ev 4]; exact gl_mul_one_one
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = GoldilocksExt5.embed (w 3 0) := by
      have hc : ∀ k : Fin 5, w 0 ⟨k.val, by omega⟩ = if k.val == 0 then w 3 0 else 0 :=
        fun k => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs4 (hWire k 1 (by decide)))
      unfold ext5OfCoords GoldilocksExt5.embed; dsimp only
      rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        GoldilocksExt5.add ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩
          ((GoldilocksExt5.embed (w 3 0)).mul (mem (w 1 18 + w 1 19 * w 1 5).toNat)) := by
      have hf := hFmaEq; rw [hfa, hfdE_of (Or.inr rfl)] at hf; rw [hMemEq]
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, add_comm] at hm
      simpa [ext5_toModel_add, ext5_toModel_mul, ext5OfCoords] using hm
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0Keep_of (by decide), ha1N,
      by simp, by simp, fun h => absurd h (by decide), fun _ => ⟨hwr0_of (by decide) (by decide), rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, beq_self_eq_true, show ((4 : Nat) == 0) = false from rfl,
      show ((4 : Nat) == 1) = false from rfl, show ((4 : Nat) == 2) = false from rfl,
      show ((4 : Nat) == 3) = false from rfl, Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt, ← hfoEq]
  · -- `op = 5`: `OP_M_STORE_IMM` (`MEM[addr] = [p2, 0..0]`, `E' = E`)
    have ⟨hAddrLt, _⟩ := hMemOk (hmem_en_of (by decide))
    have hs5 : selFsmMathA w * oh 5 = 1 := by rw [hsMa, hoh_ev 5]; exact gl_mul_one_one
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = GoldilocksExt5.embed (w 3 0) := by
      have hc : ∀ k : Fin 5, w 0 ⟨10 + k.val, by omega⟩ = if k.val == 0 then w 3 0 else 0 :=
        fun k => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs5 (hWire k 5 (by decide)))
      unfold ext5OfCoords GoldilocksExt5.embed; dsimp only
      rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        GoldilocksExt5.embed (w 3 0) := by
      have hf := hFmaEq; rw [hfaZero_of (by decide), hfd] at hf
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5OfCoords] using hm
    have hwr1 : w 2 16 + w 2 19 = 1 := by change oh 2 + oh 5 = 1; rw [hoh_ev 2, hoh_ev 5]; decide
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩,
              mem := fun a => if a == (w 1 18 + w 1 19 * w 1 5).toNat then GoldilocksExt5.embed (w 3 0) else mem a },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0Keep_of (by decide), ha1N,
      by simp, by simp, fun _ => ⟨hwr1, by rw [hfoEq]⟩, fun h => absurd rfl h.2⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, beq_self_eq_true, show ((5 : Nat) == 0) = false from rfl,
      show ((5 : Nat) == 1) = false from rfl, show ((5 : Nat) == 2) = false from rfl,
      show ((5 : Nat) == 3) = false from rfl, show ((5 : Nat) == 4) = false from rfl,
      Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt]
  · -- `op = 6`: `OP_M_REG_LIN`
    have hs6 : selFsmMathA w * oh 6 = 1 := by rw [hsMa, hoh_ev 6]; exact gl_mul_one_one
    let roh : Fin 4 → Goldilocks := fun k =>
      match k.val with | 0 => w 0 1 | 1 => w 0 2 | 2 => w 0 3 | _ => w 1 9
    let regs4 : Fin 4 → Goldilocks := fun k =>
      match k.val with | 0 => w 1 3 | 1 => w 1 4 | 2 => w 1 5 | _ => w 1 6
    have hrohBool : ∀ k : Fin 4, roh k = 0 ∨ roh k = 1 := fun k => by
      have h0 : selFsmMathA w * roh k * (roh k - 1) = Goldilocks.zero := by
        refine hres _ ?_
        unfold fsmMathAResiduals
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self⟩))
      exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMa (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
    have hrohSel : ∀ k : Fin 4, selFsmMathA w * roh k * (w 0 5 - regs4 k) = Goldilocks.zero := fun k => by
      refine hres _ ?_
      unfold fsmMathAResiduals
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hTail : ∀ (i : Nat) (hi : i < 9),
        ([ selFsmMathA w * ((roh 0 + roh 1 + roh 2 + roh 3) - oh 6),
           selFsmMathA w * oh 6 * (w 1 18 - (roh 1 + fieldOfNat 2 * roh 2 + fieldOfNat 3 * roh 3)),
           selFsmMathA w * oh 6 * (w 0 0 - w 1 19),
           selFsmMathA w * oh 6 * (w 0 10 - (w 1 5 + w 3 0)),
           selFsmMathA w * oh 6 * w 0 6,
           selFsmMathA w * oh 6 * w 0 7,
           selFsmMathA w * oh 6 * w 0 8,
           selFsmMathA w * oh 6 * w 0 9,
           selFsmMathA w * oh 6 * (w 1 12 - w 0 15) ][i]'hi) = Goldilocks.zero := fun i hi => by
      refine hres _ ?_
      unfold fsmMathAResiduals
      exact List.mem_append_right _ (List.getElem_mem hi)
    have hrSum : ((List.finRange 4).map roh).sum = 1 := by
      rw [gl_sum_fin4]
      exact (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hTail 0 (by decide)))).trans hkOp1
    obtain ⟨kr, hkr1, hkr0⟩ := gl_oneHot_unique (by decide) roh hrohBool hrSum
    have hroh_ev : ∀ k : Fin 4, roh k = if k = kr then 1 else 0 := fun k => by
      by_cases h : k = kr
      · subst h; simp [hkr1]
      · simp [h, hkr0 k h]
    have hp0_eq : w 1 18 = Goldilocks.ofNat kr.val := by
      have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hTail 1 (by decide)))
      rw [h0, hroh_ev 1, hroh_ev 2, hroh_ev 3]; fin_cases kr <;> decide
    have hp0_nat : (w 1 18).toNat = kr.val := by
      rw [hp0_eq]; exact gl_toNat_ofNat_of_lt (by unfold Goldilocks.order; omega)
    have hfb0 : w 0 5 = regs4 kr := by
      have hs : selFsmMathA w * roh kr = 1 := by rw [hsMa, hkr1]; exact gl_mul_one_one
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hrohSel kr))
    have hfa0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hTail 2 (by decide)))
    have hfd0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hTail 3 (by decide)))
    have hfb1 := gl_mul_eq_zero_of_one hs6 (hTail 4 (by decide))
    have hfb2 := gl_mul_eq_zero_of_one hs6 (hTail 5 (by decide))
    have hfb3 := gl_mul_eq_zero_of_one hs6 (hTail 6 (by decide))
    have hfb4 := gl_mul_eq_zero_of_one hs6 (hTail 7 (by decide))
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hTail 8 (by decide)))
    have hfo0_eq : w 0 15 = ((w 1 5).add (w 3 0)).add ((w 1 19).mul (regs4 kr)) := by
      apply toZMod_injective
      have hmc0 := congrArg Fp5Model.c0 (congrArg GoldilocksExt5.toModel hFmaEq)
      rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul] at hmc0
      change (w 0 15).toZMod =
        (w 0 0).toZMod * (w 0 5).toZMod +
          3 * ((w 0 1).toZMod * (w 0 9).toZMod + (w 0 2).toZMod * (w 0 8).toZMod +
               (w 0 3).toZMod * (w 0 7).toZMod + (w 0 4).toZMod * (w 0 6).toZMod) +
        (w 0 10).toZMod at hmc0
      rw [hfa0, hfb0, hfd0, hfb1, hfb2, hfb3, hfb4, gl_toZMod_zero, Goldilocks.toZMod_add] at hmc0
      rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul]
      ring_nf at hmc0 ⊢; exact hmc0
    let stN : FsmState :=
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 12, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem }
    refine ⟨stN, ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, rfl, ha1N,
      by simp [stN], by simp [stN], fun h => absurd h (by decide), fun _ => ⟨hwr0_of (by decide) (by decide), rfl⟩⟩
    have ha0_eq : ((w 1 5).add (w 3 0)).add ((w 1 19).mul (regs4 kr)) = w 1 12 := hfo0_eq.symm.trans ha0N.symm
    have hlt4 : ¬ (kr.val ≥ 4) := by omega
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, beq_self_eq_true, show ((6 : Nat) == 0) = false from rfl,
      show ((6 : Nat) == 1) = false from rfl, show ((6 : Nat) == 2) = false from rfl,
      show ((6 : Nat) == 3) = false from rfl, show ((6 : Nat) == 4) = false from rfl,
      show ((6 : Nat) == 5) = false from rfl, Bool.false_eq_true, hp0_nat, hlt4, stN]
    let mkSt (a : Goldilocks) : Option (Sum Bool FsmState) :=
      some (Sum.inr { stN with a0 := a })
    fin_cases kr <;> exact congrArg mkSt ha0_eq

/-- **`s_FsmMathB` (`W[3][4] = 1`, `op = 7..11`, finalized `#1298`) Row Soundness:**
Refines every vanishing `s_FsmMathB` row directly to `fsmStep` for `opMHorner` (self-looping
`j ≠ 0` vs exit `j = 0`), `opMFoldPair`, `opMPwTerm` (`addr = p0 + j`, `j' = j + 1, a0' = 0`),
`opMYSq`, and `opMBrEq` (`a0 = p1` vs `(a0 - p1) * inv = 1`). -/
theorem fsmMathB_row_sound (w : MacroRow Goldilocks) (hsMb : selFsmMathB w = 1)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hres : ∀ r ∈ fsmMathBResiduals w, r = Goldilocks.zero)
    (step st nxt : Nat) (hstep_lt : step < 2 ^ 24)
    (hst_lt : st < Goldilocks.order) (hnxt_lt : nxt < Goldilocks.order)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwSt : w 1 1 = Goldilocks.ofNat st)
    (hwNxt : w 3 1 = Goldilocks.ofNat nxt)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5)
    (hMemOk : (w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1) →
      let isHorner := w 2 14 + w 2 15
      let addr := (w 1 18 + (isHorner + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat
      addr < memSize ∧
      mem addr =
        ⟨isHorner * w 0 10 + w 2 16 * (w 0 0 + w 2 0) + w 2 17 * w 0 0,
         isHorner * w 0 11 + w 2 16 * (w 0 1 + w 2 1) + w 2 17 * w 0 1,
         isHorner * w 0 12 + w 2 16 * (w 0 2 + w 2 2) + w 2 17 * w 0 2,
         isHorner * w 0 13 + w 2 16 * (w 0 3 + w 2 3) + w 2 17 * w 0 3,
         isHorner * w 0 14 + w 2 16 * (w 0 4 + w 2 4) + w 2 17 * w 0 4⟩)
    (tape : FsmTape) :
    ∃ op : Nat, 7 ≤ op ∧ op < 12 ∧ w 1 17 = Goldilocks.ofNat op ∧
      let eCur : GoldilocksExt5 := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩
      let yCur : GoldilocksExt5 := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩
      let fo : GoldilocksExt5 := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
      let sCur : FsmState :=
        { step, st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6, e := eCur, y := yCur, mem }
      let entry : PhaseEntry := { op, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt }
      ∃ sNext : FsmState,
        fsmStep pubIo memSize tape entry sCur = some (Sum.inr sNext) ∧
        sNext.step = step + 1 ∧ sNext.st < Goldilocks.order ∧
        w 1 7 = Goldilocks.ofNat (step + 1) ∧ w 1 8 = Goldilocks.ofNat sNext.st ∧
        w 1 10 = sNext.idx ∧ w 1 11 = sNext.j ∧ w 1 12 = sNext.a0 ∧ w 1 13 = sNext.a1 ∧
        (sNext.e = if op = 10 ∨ op = 11 then eCur else fo) ∧
        (sNext.y = if op = 10 then fo else yCur) ∧
        sNext.mem = mem := by
  let oh : Fin 7 → Goldilocks := fun k =>
    match k.val with
    | 0 => w 2 14 | 1 => w 2 15 | 2 => w 2 16 | 3 => w 2 17
    | 4 => w 2 18 | 5 => w 1 2  | _ => w 1 9
  have hohBool : ∀ k : Fin 7, oh k = 0 ∨ oh k = 1 := fun k => by
    have h0 : selFsmMathB w * oh k * (oh k - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold fsmMathBResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMb (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hHdr : ∀ (i : Nat) (hi : i < 20),
      let ohSum := oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6
      let isHorner := oh 0 + oh 1
      let isBrEq := oh 5 + oh 6
      let opVal := fieldOfNat opMHorner * isHorner + fieldOfNat opMFoldPair * oh 2 +
        fieldOfNat opMPwTerm * oh 3 + fieldOfNat opMYSq * oh 4 + fieldOfNat opMBrEq * isBrEq
      let memEn := isHorner + oh 2 + oh 3
      ([ selFsmMathB w * (ohSum - 1),
         selFsmMathB w * (w 1 17 - opVal),
         selFsmMathB w * (w 1 7 - (w 1 0 + 1)),
         selFsmMathB w * (w 1 10 - w 1 3),
         selFsmMathB w * ((1 : Goldilocks) - oh 3) * (w 1 12 - w 1 5),
         selFsmMathB w * oh 3 * w 1 12,
         selFsmMathB w * (w 1 13 - w 1 6),
         selFsmMathB w * (w 1 4 * w 2 19 - oh 0),
         selFsmMathB w * oh 1 * w 1 4,
         selFsmMathB w * oh 0 * (w 1 8 - w 1 1),
         selFsmMathB w * oh 5 * (w 1 8 - w 3 0),
         selFsmMathB w * ((1 : Goldilocks) - oh 0 - oh 5) * (w 1 8 - w 3 1),
         selFsmMathB w * oh 0 * (w 1 11 - (w 1 4 - 1)),
         selFsmMathB w * oh 1 * w 1 11,
         selFsmMathB w * oh 3 * (w 1 11 - (w 1 4 + 1)),
         selFsmMathB w * ((1 : Goldilocks) - isHorner - oh 3) * (w 1 11 - w 1 4),
         selFsmMathB w * memEn * ((w 1 0 - w 2 10) - (w 2 11 + fieldOfNat 256 * w 2 12 + fieldOfNat 65536 * w 2 13)),
         selFsmMathB w * oh 5 * (w 1 5 - w 1 19),
         selFsmMathB w * oh 6 * (w 0 0 - (w 1 5 - w 1 19)),
         selFsmMathB w * oh 6 * (w 0 15 - 1) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_
    unfold fsmMathBResiduals
    exact List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hi))
  have hsum : ((List.finRange 7).map oh).sum = 1 := by
    rw [gl_sum_fin7]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 0 (by decide)))
  obtain ⟨kOp, hkOp1, hkOp0⟩ := gl_oneHot_unique (by decide) oh hohBool hsum
  have hoh_ev : ∀ k : Fin 7, oh k = if k = kOp then 1 else 0 := fun k => by
    by_cases h : k = kOp
    · subst h; simp [hkOp1]
    · simp [h, hkOp0 k h]
  have hstepN : w 1 7 = Goldilocks.ofNat (step + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 2 (by decide)))
    apply toZMod_injective
    rw [h, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hidxN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 3 (by decide)))
  have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 6 (by decide)))
  have ha0Keep_of : kOp ≠ 3 → w 1 12 = w 1 5 := fun hne => by
    have hs : selFsmMathB w * ((1 : Goldilocks) - oh 3) = 1 := by
      rw [hsMb, hkOp0 3 (Ne.symm hne)]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hHdr 4 (by decide)))
  have hjKeep_of : kOp ≠ 0 → kOp ≠ 1 → kOp ≠ 3 → w 1 11 = w 1 4 := fun h0 h1 h3 => by
    have hs : selFsmMathB w * ((1 : Goldilocks) - (oh 0 + oh 1) - oh 3) = 1 := by
      rw [hsMb, hkOp0 0 (Ne.symm h0), hkOp0 1 (Ne.symm h1), hkOp0 3 (Ne.symm h3)]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hHdr 15 (by decide)))
  have hFmaEq := ext5Fma_refines_mul_add _ _ _ _ hFma
  have hWire : ∀ (k : Fin 5) (i : Nat) (hi : i < 13),
      let isHorner := oh 0 + oh 1
      let oneK : Goldilocks := if k.val == 0 then 1 else 0
      ([ selFsmMathB w * isHorner * (w 0 ⟨k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selFsmMathB w * isHorner * (w 0 ⟨5 + k.val, by omega⟩ - w 2 ⟨5 + k.val, by omega⟩),
         selFsmMathB w * oh 2 * (w 0 ⟨5 + k.val, by omega⟩ - w 2 ⟨5 + k.val, by omega⟩),
         selFsmMathB w * oh 2 * (w 0 ⟨10 + k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selFsmMathB w * oh 3 * (w 0 ⟨5 + k.val, by omega⟩ - (w 2 ⟨5 + k.val, by omega⟩ - oneK)),
         selFsmMathB w * oh 3 * (w 0 ⟨10 + k.val, by omega⟩ - oneK),
         selFsmMathB w * oh 4 * (w 0 ⟨k.val, by omega⟩ - w 2 ⟨5 + k.val, by omega⟩),
         selFsmMathB w * oh 4 * (w 0 ⟨5 + k.val, by omega⟩ - w 2 ⟨5 + k.val, by omega⟩),
         selFsmMathB w * oh 4 * w 0 ⟨10 + k.val, by omega⟩,
         selFsmMathB w * oh 5 * w 0 ⟨k.val, by omega⟩,
         selFsmMathB w * oh 5 * w 0 ⟨5 + k.val, by omega⟩,
         selFsmMathB w * oh 5 * w 0 ⟨10 + k.val, by omega⟩,
         selFsmMathB w * oh 6 * w 0 ⟨10 + k.val, by omega⟩ ][i]'hi) = Goldilocks.zero := fun k i hi => by
    refine hres _ ?_
    unfold fsmMathBResiduals
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)
    by_cases hk : k.val > 0
    · simp only [hk, ↓reduceIte]; exact List.mem_append_left _ (List.getElem_mem hi)
    · simp only [hk, ↓reduceIte]; exact List.getElem_mem hi
  have hWire6hi : ∀ (k : Fin 5), k.val > 0 →
      selFsmMathB w * oh 6 * w 0 ⟨k.val, by omega⟩ = Goldilocks.zero ∧
      selFsmMathB w * oh 6 * w 0 ⟨5 + k.val, by omega⟩ = Goldilocks.zero := fun k hk => by
    constructor
    · refine hres _ ?_; unfold fsmMathBResiduals
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)
      simp only [hk, ↓reduceIte]; exact List.mem_append_right _ List.mem_cons_self
    · refine hres _ ?_; unfold fsmMathBResiduals
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)
      simp only [hk, ↓reduceIte]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hadd_j : (w 1 18).add (w 1 4) = w 1 18 + w 1 4 := rfl
  have hadd_a0 : (w 1 18).add (w 1 5) = w 1 18 + w 1 5 := rfl
  fin_cases kOp
  · -- `kOp = 0`: `OP_M_HORNER` cont (`j ≠ 0`)
    have hwOp : w 1 17 = Goldilocks.ofNat 7 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hmem_one : w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 := by
      change oh 0 + oh 1 + oh 2 + oh 3 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem_one
    have hish1 : w 2 14 + w 2 15 = 1 := by change oh 0 + oh 1 = 1; rw [hoh_ev 0, hoh_ev 1]; decide
    have hoh20 : w 2 16 = 0 := hkOp0 2 (by decide)
    have hoh30 : w 2 17 = 0 := hkOp0 3 (by decide)
    have hAddrSimp : w 1 18 + (w 2 14 + w 2 15 + w 2 17) * w 1 4 + w 2 16 * w 1 5 = w 1 18 + w 1 4 := by
      rw [hish1, hoh20, hoh30]; apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]; ring
    rw [hAddrSimp] at hAddrLt hMemEq
    have hMemFd : mem (w 1 18 + w 1 4).toNat = ⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ := by
      rw [hMemEq, hish1, hoh20, hoh30]
      have h10 : ∀ x a b : Goldilocks, 1 * x + 0 * a + 0 * b = x := fun x a b =>
        toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
      rw [h10, h10, h10, h10, h10]
    have hsh1 : selFsmMathB w * (oh 0 + oh 1) = 1 := by rw [hsMb, hoh_ev 0, hoh_ev 1]; decide
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsh1 (hWire k 0 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsh1 (hWire k 1 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        (GoldilocksExt5.mul ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩).add
          (mem (w 1 18 + w 1 4).toNat) := by
      have hf := hFmaEq; rw [hfa, hfb] at hf; dsimp only [ext5OfCoords] at hf; rw [hMemFd]; exact hf
    have hj_ne0 : w 1 4 ≠ Goldilocks.zero := by
      have hj1 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 7 (by decide)))
      rw [hoh_ev 0] at hj1
      intro hz; rw [hz] at hj1
      exact gl_one_ne_zero (toZMod_injective (by
        have hm := congrArg Goldilocks.toZMod hj1
        simpa [Goldilocks.toZMod_mul, gl_toZMod_zero, Goldilocks.toZMod_one] using hm.symm))
    have hs0 : selFsmMathB w * oh 0 = 1 := by rw [hsMb, hoh_ev 0]; exact gl_mul_one_one
    have hstN : w 1 8 = Goldilocks.ofNat st :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs0 (hHdr 9 (by decide)))).trans hwSt
    have hjN : w 1 11 = (w 1 4).sub Goldilocks.one :=
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs0 (hHdr 12 (by decide)))
    refine ⟨7, by decide, by decide, hwOp,
      { step := step + 1, st, idx := w 1 3, j := (w 1 4).sub Goldilocks.one, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hst_lt, hstepN, hstN, hidxN, hjN, ha0Keep_of (by decide), ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, beq_self_eq_true,
      show ((7 : Nat) == 0) = false from rfl, show ((7 : Nat) == 1) = false from rfl,
      show ((7 : Nat) == 2) = false from rfl, show ((7 : Nat) == 3) = false from rfl,
      show ((7 : Nat) == 4) = false from rfl, show ((7 : Nat) == 5) = false from rfl,
      show ((7 : Nat) == 6) = false from rfl, Bool.false_eq_true, hadd_j, not_le.mpr hAddrLt,
      beq_false_of_ne hj_ne0, ← hfoEq]
  · -- `kOp = 1`: `OP_M_HORNER` done (`j = 0`)
    have hwOp : w 1 17 = Goldilocks.ofNat 7 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hmem_one : w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 := by
      change oh 0 + oh 1 + oh 2 + oh 3 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem_one
    have hish1 : w 2 14 + w 2 15 = 1 := by change oh 0 + oh 1 = 1; rw [hoh_ev 0, hoh_ev 1]; decide
    have hoh20 : w 2 16 = 0 := hkOp0 2 (by decide)
    have hoh30 : w 2 17 = 0 := hkOp0 3 (by decide)
    have hAddrSimp : w 1 18 + (w 2 14 + w 2 15 + w 2 17) * w 1 4 + w 2 16 * w 1 5 = w 1 18 + w 1 4 := by
      rw [hish1, hoh20, hoh30]; apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]; ring
    rw [hAddrSimp] at hAddrLt hMemEq
    have hMemFd : mem (w 1 18 + w 1 4).toNat = ⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ := by
      rw [hMemEq, hish1, hoh20, hoh30]
      have h10 : ∀ x a b : Goldilocks, 1 * x + 0 * a + 0 * b = x := fun x a b =>
        toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
      rw [h10, h10, h10, h10, h10]
    have hsh1 : selFsmMathB w * (oh 0 + oh 1) = 1 := by rw [hsMb, hoh_ev 0, hoh_ev 1]; decide
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsh1 (hWire k 0 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsh1 (hWire k 1 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        (GoldilocksExt5.mul ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩).add
          (mem (w 1 18 + w 1 4).toNat) := by
      have hf := hFmaEq; rw [hfa, hfb] at hf; dsimp only [ext5OfCoords] at hf; rw [hMemFd]; exact hf
    have hs1 : selFsmMathB w * oh 1 = 1 := by rw [hsMb, hoh_ev 1]; exact gl_mul_one_one
    have hj0 : w 1 4 = Goldilocks.zero := gl_mul_eq_zero_of_one hs1 (hHdr 8 (by decide))
    have hjN0 : w 1 11 = Goldilocks.zero := gl_mul_eq_zero_of_one hs1 (hHdr 13 (by decide))
    have hstEn : selFsmMathB w * ((1 : Goldilocks) - oh 0 - oh 5) = 1 := by
      rw [hsMb, hoh_ev 0, hoh_ev 5]; decide
    have hstN : w 1 8 = Goldilocks.ofNat nxt :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hstEn (hHdr 11 (by decide)))).trans hwNxt
    refine ⟨7, by decide, by decide, hwOp,
      { step := step + 1, st := nxt, idx := w 1 3, j := Goldilocks.zero, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN, hstN, hidxN, hjN0, ha0Keep_of (by decide), ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, beq_self_eq_true,
      show ((7 : Nat) == 0) = false from rfl, show ((7 : Nat) == 1) = false from rfl,
      show ((7 : Nat) == 2) = false from rfl, show ((7 : Nat) == 3) = false from rfl,
      show ((7 : Nat) == 4) = false from rfl, show ((7 : Nat) == 5) = false from rfl,
      show ((7 : Nat) == 6) = false from rfl, Bool.false_eq_true]
    rw [hj0] at hAddrLt hfoEq
    rw [hadd_j]
    simp only [hj0, not_le.mpr hAddrLt, ↓reduceIte, ← hfoEq, beq_self_eq_true]
  · -- `kOp = 2`: `OP_M_FOLD_PAIR`
    have hwOp : w 1 17 = Goldilocks.ofNat 8 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hmem_one : w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 := by
      change oh 0 + oh 1 + oh 2 + oh 3 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem_one
    have hish0 : w 2 14 + w 2 15 = 0 := by change oh 0 + oh 1 = 0; rw [hoh_ev 0, hoh_ev 1]; decide
    have hoh21 : w 2 16 = 1 := hkOp1
    have hoh30 : w 2 17 = 0 := hkOp0 3 (by decide)
    have hAddrSimp : w 1 18 + (w 2 14 + w 2 15 + w 2 17) * w 1 4 + w 2 16 * w 1 5 = w 1 18 + w 1 5 := by
      rw [hish0, hoh21, hoh30]; apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]; ring
    rw [hAddrSimp] at hAddrLt hMemEq
    have hs2 : selFsmMathB w * oh 2 = 1 := by rw [hsMb, hoh_ev 2]; exact gl_mul_one_one
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs2 (hWire k 2 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs2 (hWire k 3 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfaEq : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) =
        (mem (w 1 18 + w 1 5).toNat).sub ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      rw [hMemEq, hish0, hoh21, hoh30]
      apply toModel_injective; rw [ext5_toModel_sub]
      ext <;> simp [ext5OfCoords, GoldilocksExt5.toModel, Goldilocks.toZMod_add, Goldilocks.toZMod_mul,
        Goldilocks.toZMod_zero, Goldilocks.toZMod_one]
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        (((mem (w 1 18 + w 1 5).toNat).sub ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩).mul
          ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩).add ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hf := hFmaEq; rw [hfaEq, hfb, hfd] at hf; dsimp only [ext5OfCoords] at hf; exact hf
    have hstEn : selFsmMathB w * ((1 : Goldilocks) - oh 0 - oh 5) = 1 := by
      rw [hsMb, hoh_ev 0, hoh_ev 5]; decide
    have hstN : w 1 8 = Goldilocks.ofNat nxt :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hstEn (hHdr 11 (by decide)))).trans hwNxt
    refine ⟨8, by decide, by decide, hwOp,
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN, hstN, hidxN, hjKeep_of (by decide) (by decide) (by decide),
      ha0Keep_of (by decide), ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, beq_self_eq_true,
      show ((8 : Nat) == 0) = false from rfl, show ((8 : Nat) == 1) = false from rfl,
      show ((8 : Nat) == 2) = false from rfl, show ((8 : Nat) == 3) = false from rfl,
      show ((8 : Nat) == 4) = false from rfl, show ((8 : Nat) == 5) = false from rfl,
      show ((8 : Nat) == 6) = false from rfl, show ((8 : Nat) == 7) = false from rfl,
      Bool.false_eq_true, hadd_a0, not_le.mpr hAddrLt, ← hfoEq]
  · -- `kOp = 3`: `OP_M_PW_TERM` (`addr = p0 + j`, `j' = j + 1`, `a0' = 0`)
    have hwOp : w 1 17 = Goldilocks.ofNat 9 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hmem_one : w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 := by
      change oh 0 + oh 1 + oh 2 + oh 3 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem_one
    have hish0 : w 2 14 + w 2 15 = 0 := by change oh 0 + oh 1 = 0; rw [hoh_ev 0, hoh_ev 1]; decide
    have hoh20 : w 2 16 = 0 := hkOp0 2 (by decide)
    have hoh31 : w 2 17 = 1 := hkOp1
    have hAddrSimp : w 1 18 + (w 2 14 + w 2 15 + w 2 17) * w 1 4 + w 2 16 * w 1 5 = w 1 18 + w 1 4 := by
      rw [hish0, hoh20, hoh31]; apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]; ring
    rw [hAddrSimp] at hAddrLt hMemEq
    have hs3 : selFsmMathB w * oh 3 = 1 := by rw [hsMb, hoh_ev 3]; exact gl_mul_one_one
    have hfaEq : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = mem (w 1 18 + w 1 4).toNat := by
      rw [hMemEq, hish0, hoh20, hoh31]
      apply toModel_injective
      ext <;> simp [ext5OfCoords, GoldilocksExt5.toModel, Goldilocks.toZMod_add, Goldilocks.toZMod_mul,
        Goldilocks.toZMod_zero, Goldilocks.toZMod_one]
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) =
        GoldilocksExt5.sub ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ GoldilocksExt5.one := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs3 (hWire k 4 (by decide)))
      have h0 : w 0 5 = w 2 5 - 1 := hc 0
      have h1 : w 0 6 = w 2 6 - 0 := hc 1
      have h2 : w 0 7 = w 2 7 - 0 := hc 2
      have h3 : w 0 8 = w 2 8 - 0 := hc 3
      have h4 : w 0 9 = w 2 9 - 0 := hc 4
      apply toModel_injective; rw [ext5_toModel_sub, ext5_toModel_one]
      ext <;> simp [ext5OfCoords, GoldilocksExt5.toModel, h0, h1, h2, h3, h4,
        Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = GoldilocksExt5.one := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs3 (hWire k 5 (by decide)))
      unfold ext5OfCoords GoldilocksExt5.one; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        ((mem (w 1 18 + w 1 4).toNat).mul
          (GoldilocksExt5.sub ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ GoldilocksExt5.one)).add GoldilocksExt5.one := by
      have hf := hFmaEq; rw [hfaEq, hfb, hfd] at hf; dsimp only [ext5OfCoords] at hf; exact hf
    have hstEn : selFsmMathB w * ((1 : Goldilocks) - oh 0 - oh 5) = 1 := by
      rw [hsMb, hoh_ev 0, hoh_ev 5]; decide
    have hstN : w 1 8 = Goldilocks.ofNat nxt :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hstEn (hHdr 11 (by decide)))).trans hwNxt
    have hjN : w 1 11 = (w 1 4).add Goldilocks.one :=
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs3 (hHdr 14 (by decide)))
    have ha0N0 : w 1 12 = Goldilocks.zero := gl_mul_eq_zero_of_one hs3 (hHdr 5 (by decide))
    refine ⟨9, by decide, by decide, hwOp,
      { step := step + 1, st := nxt, idx := w 1 3, j := (w 1 4).add Goldilocks.one, a0 := Goldilocks.zero, a1 := w 1 6,
        e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN, hstN, hidxN, hjN, ha0N0, ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, beq_self_eq_true,
      show ((9 : Nat) == 0) = false from rfl, show ((9 : Nat) == 1) = false from rfl,
      show ((9 : Nat) == 2) = false from rfl, show ((9 : Nat) == 3) = false from rfl,
      show ((9 : Nat) == 4) = false from rfl, show ((9 : Nat) == 5) = false from rfl,
      show ((9 : Nat) == 6) = false from rfl, show ((9 : Nat) == 7) = false from rfl,
      show ((9 : Nat) == 8) = false from rfl, Bool.false_eq_true, hadd_j, not_le.mpr hAddrLt, ← hfoEq]
  · -- `kOp = 4`: `OP_M_Y_SQ`
    have hwOp : w 1 17 = Goldilocks.ofNat 10 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hs4 : selFsmMathB w * oh 4 = 1 := by rw [hsMb, hoh_ev 4]; exact gl_mul_one_one
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs4 (hWire k 6 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs4 (hWire k 7 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = GoldilocksExt5.zero := by
      have hc := fun k : Fin 5 => gl_mul_eq_zero_of_one hs4 (hWire k 8 (by decide))
      unfold ext5OfCoords GoldilocksExt5.zero; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        GoldilocksExt5.mul ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hf := hFmaEq; rw [hfa, hfb, hfd] at hf
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5_toModel_mul, ext5OfCoords] using hm
    have hstEn : selFsmMathB w * ((1 : Goldilocks) - oh 0 - oh 5) = 1 := by
      rw [hsMb, hoh_ev 0, hoh_ev 5]; decide
    have hstN : w 1 8 = Goldilocks.ofNat nxt :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hstEn (hHdr 11 (by decide)))).trans hwNxt
    refine ⟨10, by decide, by decide, hwOp,
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, mem },
      ?_, rfl, hnxt_lt, hstepN, hstN, hidxN, hjKeep_of (by decide) (by decide) (by decide),
      ha0Keep_of (by decide), ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, beq_self_eq_true,
      show ((10 : Nat) == 0) = false from rfl, show ((10 : Nat) == 1) = false from rfl,
      show ((10 : Nat) == 2) = false from rfl, show ((10 : Nat) == 3) = false from rfl,
      show ((10 : Nat) == 4) = false from rfl, show ((10 : Nat) == 5) = false from rfl,
      show ((10 : Nat) == 6) = false from rfl, show ((10 : Nat) == 7) = false from rfl,
      show ((10 : Nat) == 8) = false from rfl, show ((10 : Nat) == 9) = false from rfl,
      Bool.false_eq_true, ← hfoEq]
  · -- `kOp = 5`: `OP_M_BR_EQ` taken (`a0 == p1`, `st' = p2`)
    have hwOp : w 1 17 = Goldilocks.ofNat 11 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hs5 : selFsmMathB w * oh 5 = 1 := by rw [hsMb, hoh_ev 5]; exact gl_mul_one_one
    have ha0_eq : w 1 5 = w 1 19 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs5 (hHdr 17 (by decide)))
    have hstN : w 1 8 = Goldilocks.ofNat (w 3 0).toNat := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs5 (hHdr 10 (by decide)))
      rw [h]; exact (gl_ofNat_toNat _).symm
    refine ⟨11, by decide, by decide, hwOp,
      { step := step + 1, st := (w 3 0).toNat, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, (w 3 0).canonical, hstepN, hstN, hidxN, hjKeep_of (by decide) (by decide) (by decide),
      ha0Keep_of (by decide), ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      beq_self_eq_true, show ((11 : Nat) == 0) = false from rfl, show ((11 : Nat) == 1) = false from rfl,
      show ((11 : Nat) == 2) = false from rfl, show ((11 : Nat) == 3) = false from rfl,
      show ((11 : Nat) == 4) = false from rfl, show ((11 : Nat) == 5) = false from rfl,
      show ((11 : Nat) == 6) = false from rfl, show ((11 : Nat) == 7) = false from rfl,
      show ((11 : Nat) == 8) = false from rfl, show ((11 : Nat) == 9) = false from rfl,
      show ((11 : Nat) == 10) = false from rfl, Bool.false_eq_true, ha0_eq]
  · -- `kOp = 6`: `OP_M_BR_EQ` not taken (`(a0 - p1) * fb[0] = 1`, `st' = nxt`)
    have hwOp : w 1 17 = Goldilocks.ofNat 11 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hs6 : selFsmMathB w * oh 6 = 1 := by rw [hsMb, hoh_ev 6]; exact gl_mul_one_one
    have hfa0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hHdr 18 (by decide)))
    have hfo0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hHdr 19 (by decide)))
    have hfd0 := gl_mul_eq_zero_of_one hs6 (hWire 0 12 (by decide))
    have hfb1 := (hWire6hi 1 (by decide)).2; have hfb2 := (hWire6hi 2 (by decide)).2
    have hfb3 := (hWire6hi 3 (by decide)).2; have hfb4 := (hWire6hi 4 (by decide)).2
    have hfb1' := gl_mul_eq_zero_of_one hs6 hfb1; have hfb2' := gl_mul_eq_zero_of_one hs6 hfb2
    have hfb3' := gl_mul_eq_zero_of_one hs6 hfb3; have hfb4' := gl_mul_eq_zero_of_one hs6 hfb4
    have ha0_ne : w 1 5 ≠ w 1 19 := by
      intro heq
      have hmc0 := congrArg Fp5Model.c0 (congrArg GoldilocksExt5.toModel hFmaEq)
      rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul] at hmc0
      change (w 0 15).toZMod =
        (w 0 0).toZMod * (w 0 5).toZMod +
          3 * ((w 0 1).toZMod * (w 0 9).toZMod + (w 0 2).toZMod * (w 0 8).toZMod +
               (w 0 3).toZMod * (w 0 7).toZMod + (w 0 4).toZMod * (w 0 6).toZMod) +
        (w 0 10).toZMod at hmc0
      have hfd0'' : w 0 10 = Goldilocks.zero := hfd0
      have hfb1'' : w 0 6 = Goldilocks.zero := hfb1'
      have hfb2'' : w 0 7 = Goldilocks.zero := hfb2'
      have hfb3'' : w 0 8 = Goldilocks.zero := hfb3'
      have hfb4'' : w 0 9 = Goldilocks.zero := hfb4'
      rw [hfo0, hfa0, heq, hfd0'', hfb1'', hfb2'', hfb3'', hfb4'', Goldilocks.toZMod_sub,
        gl_toZMod_zero, Goldilocks.toZMod_one] at hmc0
      have h10 : (1 : ZMod Goldilocks.order) = 0 := by rw [hmc0]; ring
      exact gl_one_ne_zero (toZMod_injective (by rw [Goldilocks.toZMod_one, gl_toZMod_zero]; exact h10))
    have hstEn : selFsmMathB w * ((1 : Goldilocks) - oh 0 - oh 5) = 1 := by
      rw [hsMb, hoh_ev 0, hoh_ev 5]; decide
    have hstN : w 1 8 = Goldilocks.ofNat nxt :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hstEn (hHdr 11 (by decide)))).trans hwNxt
    refine ⟨11, by decide, by decide, hwOp,
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN, hstN, hidxN, hjKeep_of (by decide) (by decide) (by decide),
      ha0Keep_of (by decide), ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      beq_self_eq_true, show ((11 : Nat) == 0) = false from rfl, show ((11 : Nat) == 1) = false from rfl,
      show ((11 : Nat) == 2) = false from rfl, show ((11 : Nat) == 3) = false from rfl,
      show ((11 : Nat) == 4) = false from rfl, show ((11 : Nat) == 5) = false from rfl,
      show ((11 : Nat) == 6) = false from rfl, show ((11 : Nat) == 7) = false from rfl,
      show ((11 : Nat) == 8) = false from rfl, show ((11 : Nat) == 9) = false from rfl,
      show ((11 : Nat) == 10) = false from rfl, Bool.false_eq_true, beq_false_of_ne ha0_ne]

/-- **`s_FsmMerkle` (`W[3][3] = 1`, `op = 12..18`, finalized `#1298`) Row Soundness:**
Refines every vanishing `s_FsmMerkle` row directly to `fsmStep`:
- `op = 17` (`OP_FSM_HALT_ACCEPT`): enforces `a0 = 1`, `step' = 0`, `st' = 0xFFFF`, `idx' = j' = a0' = a1' = 0`,
  and `fsmStep ... = some (Sum.inl true)`!
- `op ∈ {12..16, 18}`: advances `step' = step + 1` matching `fsmStep` (`LEAF_R0_EVEN`, `LEAF_R0_ODD`,
  `ASSERT_E0`, `OP_M_MUL_MEM`, `INV`, `RET_A0`, `addr = p0 + p1 * a0`)! -/
theorem fsmMerkle_row_sound (w : MacroRow Goldilocks) (hsMk : selFsmMerkle w = 1)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hres : ∀ r ∈ fsmMerkleResiduals w, r = Goldilocks.zero)
    (step st nxt : Nat) (hstep_lt : step < 2 ^ 24) (hnxt_lt : nxt < Goldilocks.order)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwSt : w 1 1 = Goldilocks.ofNat st)
    (hwNxt : w 3 1 = Goldilocks.ofNat nxt)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5)
    (hMemOk : (w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1) →
      let isR0 := w 2 14 + w 2 15
      let addr := (w 1 18 + w 1 19 * w 1 5).toNat
      addr < memSize ∧
      mem addr =
        ⟨isR0 * w 0 10 + (w 2 17 + w 2 18) * w 0 5,
         isR0 * w 0 11 + (w 2 17 + w 2 18) * w 0 6,
         isR0 * w 0 12 + (w 2 17 + w 2 18) * w 0 7,
         isR0 * w 0 13 + (w 2 17 + w 2 18) * w 0 8,
         isR0 * w 0 14 + (w 2 17 + w 2 18) * w 0 9⟩)
    (tape : FsmTape)
    (hWit : tape.witScalar step = w 2 19)
    (hInv : tape.invWit step = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hRpc : w 2 15 = 1 → tape.packTable (w 2 0).toNat = ((w 1 6).toNat.toUInt64, (w 2 19).toNat.toUInt64)) :
    ∃ op : Nat, 12 ≤ op ∧ op < 19 ∧ w 1 17 = Goldilocks.ofNat op ∧
      let eCur : GoldilocksExt5 := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩
      let yCur : GoldilocksExt5 := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩
      let fo : GoldilocksExt5 := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
      let sCur : FsmState :=
        { step, st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6, e := eCur, y := yCur, mem }
      let entry : PhaseEntry := { op, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt }
      (op = 17 ∧ w 1 5 = 1 ∧ w 1 7 = 0 ∧ w 1 8 = Goldilocks.ofNat fsmHaltSentinel ∧
        w 1 10 = 0 ∧ w 1 11 = 0 ∧ w 1 12 = 0 ∧ w 1 13 = 0 ∧
        fsmStep pubIo memSize tape entry sCur = some (Sum.inl true)) ∨
      (op ≠ 17 ∧
        ∃ sNext : FsmState,
          fsmStep pubIo memSize tape entry sCur = some (Sum.inr sNext) ∧
          sNext.step = step + 1 ∧ sNext.st < Goldilocks.order ∧
          w 1 7 = Goldilocks.ofNat (step + 1) ∧ w 1 8 = Goldilocks.ofNat sNext.st ∧
          w 1 10 = sNext.idx ∧ w 1 11 = sNext.j ∧ w 1 12 = sNext.a0 ∧ w 1 13 = sNext.a1 ∧
          (sNext.e =
            if op = 13 then ⟨w 2 0 + 1, w 2 1, w 2 2, w 2 3, w 2 4⟩
            else if op = 15 then fo
            else if op = 16 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
            else eCur) ∧
          sNext.y = yCur ∧
          ((op = 12 ∨ op = 13) →
            w 2 14 + w 2 15 = 1 ∧
            sNext.mem = fun a => if a == (w 1 18 + w 1 19 * w 1 5).toNat then fo else mem a) ∧
          ((op ≠ 12 ∧ op ≠ 13) → w 2 14 + w 2 15 = 0 ∧ sNext.mem = mem)) := by
  have _ := hwSt
  let oh : Fin 7 → Goldilocks := fun k =>
    match k.val with
    | 0 => w 2 14 | 1 => w 2 15 | 2 => w 2 16 | 3 => w 2 17
    | 4 => w 2 18 | 5 => w 1 2  | _ => w 1 9
  have hohBool : ∀ k : Fin 7, oh k = 0 ∨ oh k = 1 := fun k => by
    have h0 : selFsmMerkle w * oh k * (oh k - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold fsmMerkleResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMk (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hHdr : ∀ (i : Nat) (hi : i < 13),
      let ohSum := oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6
      let opVal := fieldOfNat opMrkLeafR0Even * oh 0 + fieldOfNat opMrkLeafR0Odd * oh 1 +
        fieldOfNat opMrkAssertE0 * oh 2 + fieldOfNat opMMulMem * oh 3 +
        fieldOfNat opMrkInv * oh 4 + fieldOfNat opFsmHaltAccept * oh 5 +
        fieldOfNat opFsmRetA0 * oh 6
      let isR0 := oh 0 + oh 1
      let memEn := isR0 + oh 3 + oh 4
      let notHalt := (1 : Goldilocks) - oh 5
      let stNxt := notHalt - oh 6
      let keepA0 := oh 2 + oh 3 + oh 4 + oh 6
      ([ selFsmMerkle w * (ohSum - 1),
         selFsmMerkle w * (w 1 17 - opVal),
         selFsmMerkle w * memEn * ((w 1 0 - w 2 10) - (w 2 11 + fieldOfNat 256 * w 2 12 + fieldOfNat 65536 * w 2 13)),
         selFsmMerkle w * notHalt * (w 1 7 - (w 1 0 + 1)),
         selFsmMerkle w * notHalt * (w 1 10 - w 1 3),
         selFsmMerkle w * stNxt * (w 1 8 - w 3 1),
         selFsmMerkle w * oh 6 * (w 1 8 - w 1 5),
         selFsmMerkle w * isR0 * (w 1 11 - (w 1 4 + 1)),
         selFsmMerkle w * (notHalt - isR0) * (w 1 11 - w 1 4),
         selFsmMerkle w * isR0 * (w 1 12 - (w 1 5 + 1)),
         selFsmMerkle w * keepA0 * (w 1 12 - w 1 5),
         selFsmMerkle w * oh 0 * (w 1 13 - w 2 19),
         selFsmMerkle w * (notHalt - oh 0) * (w 1 13 - w 1 6) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_
    unfold fsmMerkleResiduals
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hi)))
  have hWire : ∀ (k : Fin 5) (i : Nat) (hi : i < 9),
      let isR0 := oh 0 + oh 1
      let zeroFaFb := oh 2 + oh 5 + oh 6
      let zeroFd := oh 3 + oh 4 + oh 5 + oh 6
      let oneK : Goldilocks := if k.val == 0 then 1 else 0
      let auxK : Goldilocks := if k.val == 0 then w 2 19 else 0
      ([ selFsmMerkle w * isR0 * (w 0 ⟨k.val, by omega⟩ - w 2 ⟨5 + k.val, by omega⟩),
         selFsmMerkle w * isR0 * (w 0 ⟨5 + k.val, by omega⟩ - auxK),
         selFsmMerkle w * oh 3 * (w 0 ⟨k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selFsmMerkle w * oh 2 * (w 0 ⟨10 + k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selFsmMerkle w * oh 2 * w 0 ⟨15 + k.val, by omega⟩,
         selFsmMerkle w * oh 4 * (w 0 ⟨15 + k.val, by omega⟩ - oneK),
         selFsmMerkle w * zeroFaFb * w 0 ⟨k.val, by omega⟩,
         selFsmMerkle w * zeroFaFb * w 0 ⟨5 + k.val, by omega⟩,
         selFsmMerkle w * zeroFd * w 0 ⟨10 + k.val, by omega⟩ ][i]'hi) = Goldilocks.zero := fun k i hi => by
    refine hres _ ?_
    unfold fsmMerkleResiduals
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.getElem_mem hi⟩))
  have hHalt : ∀ (i : Nat) (hi : i < 7),
      ([ selFsmMerkle w * oh 5 * (w 1 5 - 1),
         selFsmMerkle w * oh 5 * w 1 7,
         selFsmMerkle w * oh 5 * (w 1 8 - fieldOfNat fsmHaltSentinel),
         selFsmMerkle w * oh 5 * w 1 10,
         selFsmMerkle w * oh 5 * w 1 11,
         selFsmMerkle w * oh 5 * w 1 12,
         selFsmMerkle w * oh 5 * w 1 13 ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_
    unfold fsmMerkleResiduals
    exact List.mem_append_right _ (List.getElem_mem hi)
  have hsum : ((List.finRange 7).map oh).sum = 1 := by
    rw [gl_sum_fin7]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMk (hHdr 0 (by decide)))
  obtain ⟨kOp, hkOp1, hkOp0⟩ := gl_oneHot_unique (by decide) oh hohBool hsum
  have hoh_ev : ∀ k : Fin 7, oh k = if k = kOp then 1 else 0 := fun k => by
    by_cases h : k = kOp
    · subst h; simp [hkOp1]
    · simp [h, hkOp0 k h]
  have hwOp : w 1 17 = Goldilocks.ofNat (12 + kOp.val) := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMk (hHdr 1 (by decide)))
    rw [h0, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]
    fin_cases kOp <;> decide
  have hFmaEq := ext5Fma_refines_mul_add _ _ _ _ hFma
  have hstepN_of : kOp.val ≠ 5 → w 1 7 = Goldilocks.ofNat (step + 1) := fun hne => by
    have hs : selFsmMerkle w * ((1 : Goldilocks) - oh 5) = 1 := by
      rw [hsMk, hoh_ev 5]; fin_cases kOp <;> simp at hne ⊢ <;> decide
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hHdr 3 (by decide)))
    apply toZMod_injective
    rw [h, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hidxN_of : kOp.val ≠ 5 → w 1 10 = w 1 3 := fun hne => by
    have hs : selFsmMerkle w * ((1 : Goldilocks) - oh 5) = 1 := by
      rw [hsMk, hoh_ev 5]; fin_cases kOp <;> simp at hne ⊢ <;> decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hHdr 4 (by decide)))
  have hstN_of : kOp.val < 5 → w 1 8 = Goldilocks.ofNat nxt := fun hlt => by
    have hs : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - oh 6) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 6]; fin_cases kOp <;> simp at hlt ⊢ <;> decide
    exact (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hHdr 5 (by decide)))).trans hwNxt
  have haddr_eq : (w 1 18).add ((w 1 19).mul (w 1 5)) = w 1 18 + w 1 19 * w 1 5 := rfl
  refine ⟨12 + kOp.val, by omega, by omega, hwOp, ?_⟩
  fin_cases kOp
  · -- `op = 12`: `OP_MRK_LEAF_R0_EVEN`
    right
    have hisR0 : w 2 14 + w 2 15 = 1 := by change oh 0 + oh 1 = 1; rw [hoh_ev 0, hoh_ev 1]; decide
    have hmem1 : w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 := by
      change oh 0 + oh 1 + oh 3 + oh 4 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 3, hoh_ev 4]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem1
    have hmk30 : w 2 17 = 0 := hkOp0 3 (by decide)
    have hmk40 : w 2 18 = 0 := hkOp0 4 (by decide)
    have hMemFd : mem (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ := by
      rw [hMemEq, hisR0, hmk30, hmk40]
      have h10 : ∀ x y : Goldilocks, 1 * x + (0 + 0) * y = x := fun x y =>
        toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
      rw [h10, h10, h10, h10, h10]
    have hsR0 : selFsmMerkle w * (oh 0 + oh 1) = 1 := by rw [hsMk, hoh_ev 0, hoh_ev 1]; decide
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hWire k 0 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) = GoldilocksExt5.embed (w 2 19) := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hWire k 1 (by decide)))
      unfold ext5OfCoords GoldilocksExt5.embed; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        (GoldilocksExt5.mul ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ (GoldilocksExt5.embed (w 2 19))).add
          (mem (w 1 18 + w 1 19 * w 1 5).toNat) := by
      have hf := hFmaEq; rw [hfa, hfb] at hf; dsimp only [ext5OfCoords] at hf; rw [hMemFd]; exact hf
    have hjN : w 1 11 = (w 1 4).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hHdr 7 (by decide)))
    have ha0N : w 1 12 = (w 1 5).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hHdr 9 (by decide)))
    have hs0 : selFsmMerkle w * oh 0 = 1 := by rw [hsMk, hoh_ev 0]; exact gl_mul_one_one
    have ha1N : w 1 13 = w 2 19 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs0 (hHdr 11 (by decide)))
    refine ⟨by decide,
      { step := step + 1, st := nxt, idx := w 1 3, j := (w 1 4).add Goldilocks.one,
        a0 := (w 1 5).add Goldilocks.one, a1 := w 2 19,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩,
        mem := fun a => if a == (w 1 18 + w 1 19 * w 1 5).toNat then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else mem a },
      ?_, rfl, hnxt_lt, hstepN_of (by decide), hstN_of (by decide), hidxN_of (by decide), hjN, ha0N, ha1N,
      by simp, rfl, fun _ => ⟨hisR0, rfl⟩, fun h => absurd rfl h.1⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, beq_self_eq_true, show ((12 : Nat) == 0) = false from rfl,
      show ((12 : Nat) == 1) = false from rfl, show ((12 : Nat) == 2) = false from rfl,
      show ((12 : Nat) == 3) = false from rfl, show ((12 : Nat) == 4) = false from rfl,
      show ((12 : Nat) == 5) = false from rfl, show ((12 : Nat) == 6) = false from rfl,
      show ((12 : Nat) == 7) = false from rfl, show ((12 : Nat) == 8) = false from rfl,
      show ((12 : Nat) == 9) = false from rfl, show ((12 : Nat) == 10) = false from rfl,
      show ((12 : Nat) == 11) = false from rfl, Bool.false_eq_true, hWit, haddr_eq, not_le.mpr hAddrLt]
    rw [← hfoEq]
  · -- `op = 13`: `OP_MRK_LEAF_R0_ODD`
    right
    have hisR0 : w 2 14 + w 2 15 = 1 := by change oh 0 + oh 1 = 1; rw [hoh_ev 0, hoh_ev 1]; decide
    have hmem1 : w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 := by
      change oh 0 + oh 1 + oh 3 + oh 4 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 3, hoh_ev 4]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem1
    have hmk30 : w 2 17 = 0 := hkOp0 3 (by decide)
    have hmk40 : w 2 18 = 0 := hkOp0 4 (by decide)
    have hMemFd : mem (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ := by
      rw [hMemEq, hisR0, hmk30, hmk40]
      have h10 : ∀ x y : Goldilocks, 1 * x + (0 + 0) * y = x := fun x y =>
        toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
      rw [h10, h10, h10, h10, h10]
    have hsR0 : selFsmMerkle w * (oh 0 + oh 1) = 1 := by rw [hsMk, hoh_ev 0, hoh_ev 1]; decide
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hWire k 0 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) = GoldilocksExt5.embed (w 2 19) := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hWire k 1 (by decide)))
      unfold ext5OfCoords GoldilocksExt5.embed; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        (GoldilocksExt5.mul ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ (GoldilocksExt5.embed (w 2 19))).add
          (mem (w 1 18 + w 1 19 * w 1 5).toNat) := by
      have hf := hFmaEq; rw [hfa, hfb] at hf; dsimp only [ext5OfCoords] at hf; rw [hMemFd]; exact hf
    have hjN : w 1 11 = (w 1 4).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hHdr 7 (by decide)))
    have ha0N : w 1 12 = (w 1 5).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hHdr 9 (by decide)))
    have hsa1 : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - oh 0) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0]; decide
    have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa1 (hHdr 12 (by decide)))
    have hpack := hRpc hkOp1
    refine ⟨by decide,
      { step := step + 1, st := nxt, idx := w 1 3, j := (w 1 4).add Goldilocks.one,
        a0 := (w 1 5).add Goldilocks.one, a1 := w 1 6,
        e := ⟨(w 2 0).add Goldilocks.one, w 2 1, w 2 2, w 2 3, w 2 4⟩,
        y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩,
        mem := fun a => if a == (w 1 18 + w 1 19 * w 1 5).toNat then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else mem a },
      ?_, rfl, hnxt_lt, hstepN_of (by decide), hstN_of (by decide), hidxN_of (by decide), hjN, ha0N, ha1N,
      by simp; rfl, rfl, fun _ => ⟨hisR0, rfl⟩, fun h => absurd rfl h.2⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, opMrkLeafR0Odd, beq_self_eq_true, show ((13 : Nat) == 0) = false from rfl,
      show ((13 : Nat) == 1) = false from rfl, show ((13 : Nat) == 2) = false from rfl,
      show ((13 : Nat) == 3) = false from rfl, show ((13 : Nat) == 4) = false from rfl,
      show ((13 : Nat) == 5) = false from rfl, show ((13 : Nat) == 6) = false from rfl,
      show ((13 : Nat) == 7) = false from rfl, show ((13 : Nat) == 8) = false from rfl,
      show ((13 : Nat) == 9) = false from rfl, show ((13 : Nat) == 10) = false from rfl,
      show ((13 : Nat) == 11) = false from rfl, show ((13 : Nat) == 12) = false from rfl,
      Bool.false_eq_true, hWit, haddr_eq, not_le.mpr hAddrLt, hpack, bne_self_eq_false]
    rw [← hfoEq]
  · -- `op = 14`: `OP_MRK_ASSERT_E0`
    right
    have hs2 : selFsmMerkle w * oh 2 = 1 := by rw [hsMk, hoh_ev 2]; exact gl_mul_one_one
    have hsz : selFsmMerkle w * (oh 2 + oh 5 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 2, hoh_ev 5, hoh_ev 6]; decide
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = GoldilocksExt5.zero := by
      have hc := fun k : Fin 5 => gl_mul_eq_zero_of_one hsz (hWire k 6 (by decide))
      unfold ext5OfCoords GoldilocksExt5.zero; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs2 (hWire k 3 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfo0 : ext5OfCoords (fun k => w 0 ⟨15 + k.val, by omega⟩) = GoldilocksExt5.zero := by
      have hc := fun k : Fin 5 => gl_mul_eq_zero_of_one hs2 (hWire k 4 (by decide))
      unfold ext5OfCoords GoldilocksExt5.zero; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]
    have heZero : (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5) = GoldilocksExt5.zero := by
      have hf := hFmaEq; rw [hfa, hfd, hfo0] at hf
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero] using hm.symm
    have hsj : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - (oh 0 + oh 1)) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0, hoh_ev 1]; decide
    have hjN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsj (hHdr 8 (by decide)))
    have hsa0 : selFsmMerkle w * (oh 2 + oh 3 + oh 4 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 6]; decide
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa0 (hHdr 10 (by decide)))
    have hsa1 : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - oh 0) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0]; decide
    have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa1 (hHdr 12 (by decide)))
    have hr00 : w 2 14 + w 2 15 = 0 := by change oh 0 + oh 1 = 0; rw [hoh_ev 0, hoh_ev 1]; decide
    refine ⟨by decide,
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN_of (by decide), hstN_of (by decide), hidxN_of (by decide), hjN, ha0N, ha1N,
      by simp, rfl, fun h => absurd h (by decide), fun _ => ⟨hr00, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0, beq_self_eq_true,
      show ((14 : Nat) == 0) = false from rfl, show ((14 : Nat) == 1) = false from rfl,
      show ((14 : Nat) == 2) = false from rfl, show ((14 : Nat) == 3) = false from rfl,
      show ((14 : Nat) == 4) = false from rfl, show ((14 : Nat) == 5) = false from rfl,
      show ((14 : Nat) == 6) = false from rfl, show ((14 : Nat) == 7) = false from rfl,
      show ((14 : Nat) == 8) = false from rfl, show ((14 : Nat) == 9) = false from rfl,
      show ((14 : Nat) == 10) = false from rfl, show ((14 : Nat) == 11) = false from rfl,
      show ((14 : Nat) == 12) = false from rfl, show ((14 : Nat) == 13) = false from rfl,
      Bool.false_eq_true]
    rw [heZero]; simp only [beq_self_eq_true, ↓reduceIte]
  · -- `op = 15`: `OP_M_MUL_MEM` (`E' = E * MEM[p0 + p1 * a0]`)
    right
    have hmem1 : w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 := by
      change oh 0 + oh 1 + oh 3 + oh 4 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 3, hoh_ev 4]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem1
    have hr00 : w 2 14 + w 2 15 = 0 := by change oh 0 + oh 1 = 0; rw [hoh_ev 0, hoh_ev 1]; decide
    have hmk31 : w 2 17 = 1 := hkOp1
    have hmk40 : w 2 18 = 0 := hkOp0 4 (by decide)
    have hMemFb : mem (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ := by
      rw [hMemEq, hr00, hmk31, hmk40]
      have h01 : ∀ x y : Goldilocks, 0 * x + (1 + 0) * y = y := fun x y =>
        toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
      rw [h01, h01, h01, h01, h01]
    have hs3 : selFsmMerkle w * oh 3 = 1 := by rw [hsMk, hoh_ev 3]; exact gl_mul_one_one
    have hsfd : selFsmMerkle w * (oh 3 + oh 4 + oh 5 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs3 (hWire k 2 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = GoldilocksExt5.zero := by
      have hc := fun k : Fin 5 => gl_mul_eq_zero_of_one hsfd (hWire k 8 (by decide))
      unfold ext5OfCoords GoldilocksExt5.zero; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        GoldilocksExt5.mul ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ (mem (w 1 18 + w 1 19 * w 1 5).toNat) := by
      have hf := hFmaEq; rw [hfa, hfd] at hf; rw [hMemFb]
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5_toModel_mul, ext5OfCoords] using hm
    have hsj : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - (oh 0 + oh 1)) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0, hoh_ev 1]; decide
    have hjN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsj (hHdr 8 (by decide)))
    have hsa0 : selFsmMerkle w * (oh 2 + oh 3 + oh 4 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 6]; decide
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa0 (hHdr 10 (by decide)))
    have hsa1 : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - oh 0) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0]; decide
    have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa1 (hHdr 12 (by decide)))
    refine ⟨by decide,
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN_of (by decide), hstN_of (by decide), hidxN_of (by decide), hjN, ha0N, ha1N,
      by simp, rfl, fun h => absurd h (by decide), fun _ => ⟨hr00, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0, opMMulMem, beq_self_eq_true,
      show ((15 : Nat) == 0) = false from rfl, show ((15 : Nat) == 1) = false from rfl,
      show ((15 : Nat) == 2) = false from rfl, show ((15 : Nat) == 3) = false from rfl,
      show ((15 : Nat) == 4) = false from rfl, show ((15 : Nat) == 5) = false from rfl,
      show ((15 : Nat) == 6) = false from rfl, show ((15 : Nat) == 7) = false from rfl,
      show ((15 : Nat) == 8) = false from rfl, show ((15 : Nat) == 9) = false from rfl,
      show ((15 : Nat) == 10) = false from rfl, show ((15 : Nat) == 11) = false from rfl,
      show ((15 : Nat) == 12) = false from rfl, show ((15 : Nat) == 13) = false from rfl,
      show ((15 : Nat) == 14) = false from rfl, Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt, ← hfoEq]
  · -- `op = 16`: `OP_MRK_INV`
    right
    have hmem1 : w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 := by
      change oh 0 + oh 1 + oh 3 + oh 4 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 3, hoh_ev 4]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem1
    have hr00 : w 2 14 + w 2 15 = 0 := by change oh 0 + oh 1 = 0; rw [hoh_ev 0, hoh_ev 1]; decide
    have hmk30 : w 2 17 = 0 := hkOp0 3 (by decide)
    have hmk41 : w 2 18 = 1 := hkOp1
    have hMemFb : mem (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ := by
      rw [hMemEq, hr00, hmk30, hmk41]
      have h01 : ∀ x y : Goldilocks, 0 * x + (0 + 1) * y = y := fun x y =>
        toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
      rw [h01, h01, h01, h01, h01]
    have hs4 : selFsmMerkle w * oh 4 = 1 := by rw [hsMk, hoh_ev 4]; exact gl_mul_one_one
    have hsfd : selFsmMerkle w * (oh 3 + oh 4 + oh 5 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = GoldilocksExt5.zero := by
      have hc := fun k : Fin 5 => gl_mul_eq_zero_of_one hsfd (hWire k 8 (by decide))
      unfold ext5OfCoords GoldilocksExt5.zero; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]
    have hfo1 : ext5OfCoords (fun k => w 0 ⟨15 + k.val, by omega⟩) = GoldilocksExt5.one := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs4 (hWire k 5 (by decide)))
      unfold ext5OfCoords GoldilocksExt5.one; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hmul1 : GoldilocksExt5.mul ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ (mem (w 1 18 + w 1 19 * w 1 5).toNat) =
        GoldilocksExt5.one := by
      have hf := hFmaEq; rw [hfd, hfo1] at hf; rw [hMemFb]
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5_toModel_mul, ext5OfCoords] using hm.symm
    have hsj : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - (oh 0 + oh 1)) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0, hoh_ev 1]; decide
    have hjN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsj (hHdr 8 (by decide)))
    have hsa0 : selFsmMerkle w * (oh 2 + oh 3 + oh 4 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 6]; decide
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa0 (hHdr 10 (by decide)))
    have hsa1 : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - oh 0) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0]; decide
    have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa1 (hHdr 12 (by decide)))
    refine ⟨by decide,
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN_of (by decide), hstN_of (by decide), hidxN_of (by decide), hjN, ha0N, ha1N,
      by simp, rfl, fun h => absurd h (by decide), fun _ => ⟨hr00, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0, opMMulMem, opMrkInv, beq_self_eq_true,
      show ((16 : Nat) == 0) = false from rfl, show ((16 : Nat) == 1) = false from rfl,
      show ((16 : Nat) == 2) = false from rfl, show ((16 : Nat) == 3) = false from rfl,
      show ((16 : Nat) == 4) = false from rfl, show ((16 : Nat) == 5) = false from rfl,
      show ((16 : Nat) == 6) = false from rfl, show ((16 : Nat) == 7) = false from rfl,
      show ((16 : Nat) == 8) = false from rfl, show ((16 : Nat) == 9) = false from rfl,
      show ((16 : Nat) == 10) = false from rfl, show ((16 : Nat) == 11) = false from rfl,
      show ((16 : Nat) == 12) = false from rfl, show ((16 : Nat) == 13) = false from rfl,
      show ((16 : Nat) == 14) = false from rfl, show ((16 : Nat) == 15) = false from rfl,
      Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt]
    rw [hInv, hmul1]; simp only [beq_self_eq_true, ↓reduceIte]
  · -- `op = 17`: `OP_FSM_HALT_ACCEPT`
    left
    have hs5 : selFsmMerkle w * oh 5 = 1 := by rw [hsMk, hoh_ev 5]; exact gl_mul_one_one
    have ha01 : w 1 5 = 1 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs5 (hHalt 0 (by decide)))
    have hst0 := gl_mul_eq_zero_of_one hs5 (hHalt 1 (by decide))
    have hstH : w 1 8 = Goldilocks.ofNat fsmHaltSentinel := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs5 (hHalt 2 (by decide)))
      exact h.trans (toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat]))
    have hidx0 := gl_mul_eq_zero_of_one hs5 (hHalt 3 (by decide))
    have hj0 := gl_mul_eq_zero_of_one hs5 (hHalt 4 (by decide))
    have ha00 := gl_mul_eq_zero_of_one hs5 (hHalt 5 (by decide))
    have ha10 := gl_mul_eq_zero_of_one hs5 (hHalt 6 (by decide))
    refine ⟨rfl, ha01, hst0, hstH, hidx0, hj0, ha00, ha10, ?_⟩
    have ha01' : w 1 5 = Goldilocks.one := ha01
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0, opMMulMem, opMrkInv, opFsmHaltAccept,
      beq_self_eq_true, show ((17 : Nat) == 0) = false from rfl, show ((17 : Nat) == 1) = false from rfl,
      show ((17 : Nat) == 2) = false from rfl, show ((17 : Nat) == 3) = false from rfl,
      show ((17 : Nat) == 4) = false from rfl, show ((17 : Nat) == 5) = false from rfl,
      show ((17 : Nat) == 6) = false from rfl, show ((17 : Nat) == 7) = false from rfl,
      show ((17 : Nat) == 8) = false from rfl, show ((17 : Nat) == 9) = false from rfl,
      show ((17 : Nat) == 10) = false from rfl, show ((17 : Nat) == 11) = false from rfl,
      show ((17 : Nat) == 12) = false from rfl, show ((17 : Nat) == 13) = false from rfl,
      show ((17 : Nat) == 14) = false from rfl, show ((17 : Nat) == 15) = false from rfl,
      show ((17 : Nat) == 16) = false from rfl, Bool.false_eq_true, ha01']
  · -- `op = 18`: `OP_FSM_RET_A0`
    right
    have hs6 : selFsmMerkle w * oh 6 = 1 := by rw [hsMk, hoh_ev 6]; exact gl_mul_one_one
    have hstN : w 1 8 = Goldilocks.ofNat (w 1 5).toNat :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hHdr 6 (by decide)))).trans (gl_ofNat_toNat _).symm
    have hsj : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - (oh 0 + oh 1)) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0, hoh_ev 1]; decide
    have hjN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsj (hHdr 8 (by decide)))
    have hsa0 : selFsmMerkle w * (oh 2 + oh 3 + oh 4 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 6]; decide
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa0 (hHdr 10 (by decide)))
    have hsa1 : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - oh 0) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0]; decide
    have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa1 (hHdr 12 (by decide)))
    have hr00 : w 2 14 + w 2 15 = 0 := by change oh 0 + oh 1 = 0; rw [hoh_ev 0, hoh_ev 1]; decide
    refine ⟨by decide,
      { step := step + 1, st := (w 1 5).toNat, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, (w 1 5).canonical, hstepN_of (by decide), hstN, hidxN_of (by decide), hjN, ha0N, ha1N,
      by simp, rfl, fun h => absurd h (by decide), fun _ => ⟨hr00, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0, opMMulMem, opMrkInv, opFsmHaltAccept,
      opFsmRetA0, beq_self_eq_true, show ((18 : Nat) == 0) = false from rfl,
      show ((18 : Nat) == 1) = false from rfl, show ((18 : Nat) == 2) = false from rfl,
      show ((18 : Nat) == 3) = false from rfl, show ((18 : Nat) == 4) = false from rfl,
      show ((18 : Nat) == 5) = false from rfl, show ((18 : Nat) == 6) = false from rfl,
      show ((18 : Nat) == 7) = false from rfl, show ((18 : Nat) == 8) = false from rfl,
      show ((18 : Nat) == 9) = false from rfl, show ((18 : Nat) == 10) = false from rfl,
      show ((18 : Nat) == 11) = false from rfl, show ((18 : Nat) == 12) = false from rfl,
      show ((18 : Nat) == 13) = false from rfl, show ((18 : Nat) == 14) = false from rfl,
      show ((18 : Nat) == 15) = false from rfl, show ((18 : Nat) == 16) = false from rfl,
      show ((18 : Nat) == 17) = false from rfl, Bool.false_eq_true]

/-- **`s_FsmCh` (`W[3][5] = 1`, `op = 19..38`, finalized `#1298`) Row Soundness:**
Refines every vanishing `s_FsmCh` row (all 20 I/O, BLAKE2b, `OP_CH_STORE_A0`, Merkle-merge with
`Y[0]` auto-step `+26` & `idx' = idx + 1`, Mark-Node `active: 1 → 0` with `s_v < 4096`, DAG Push/Pop,
and register-move opcodes) directly to `fsmStep`! -/
theorem fsmCh_row_sound (w : MacroRow Goldilocks) (hsCh : selFsmCh w = 1)
    (hres : ∀ r ∈ fsmChResiduals w, r = Goldilocks.zero)
    (step st nxt : Nat) (hstep_lt : step < 2 ^ 24)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwSt : w 1 1 = Goldilocks.ofNat st)
    (hwNxt : w 3 1 = Goldilocks.ofNat nxt)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5) (tape : FsmTape)
    (hWitS :
      (fsmChOh w ⟨10, by decide⟩ = 1 → tape.witScalar step = w 0 5 + fieldOfNat 256 * w 0 6) ∧
      (fsmChOh w ⟨10, by decide⟩ = 0 → tape.witScalar step = w 1 12))
    (hWitSib : ∀ k : Fin 8, tape.witSib step k = w 0 ⟨k.val, by omega⟩)
    (hRpc :
      (fsmChOh w ⟨0, by decide⟩ = 1 → pubIo (w 1 18 + w 1 4).toNat = some (w 0 0, w 0 1, w 0 2, w 0 3)) ∧
      (fsmChOh w ⟨1, by decide⟩ = 1 →
        (w 1 19).toNat < 2 ∧ (w 3 0).toNat < 2 ∧ (w 1 18 + w 1 6).toNat < 2 ^ 32 ∧
        ((w 3 0).toNat = 1 → (w 2 0).toNat < numBlake2bDomains) ∧
        tape.b2Table (w 1 5).toNat =
          Blake2b.compress
            (if (w 3 0).toNat == 1 then blake2bDomainH0 (w 2 0).toNat else tape.b2Table (w 2 0).toNat)
            (packTableBlock tape.packTable (w 1 5).toNat)
            (w 1 18 + w 1 6).toNat.toUInt64 0 ((w 1 19).toNat == 1)) ∧
      (fsmChOh w ⟨2, by decide⟩ = 1 → (w 1 18).toNat < memSize) ∧
      (fsmChOh w ⟨3, by decide⟩ = 1 →
        (w 1 4).toNat < 4 ∧ digest64LaneLimbs (tape.b2Table (w 1 5).toNat) (w 1 4).toNat = (w 0 0, w 0 1, w 0 2, w 0 3)) ∧
      (fsmChOh w ⟨4, by decide⟩ = 1 →
        tape.packTable (w 1 5).toNat = ((w 1 6).toNat.toUInt64, (w 2 0).toNat.toUInt64)) ∧
      (fsmChOh w ⟨5, by decide⟩ = 1 →
        (w 2 0).toNat < 2 ^ 32 ∧ (w 2 1).toNat < 2 ^ 32 ∧ (w 2 2).toNat < 2 ^ 32 ∧ (w 2 3).toNat < 2 ^ 32 ∧
        tape.packTable (w 1 5).toNat =
          ((w 2 0).toNat.toUInt64 ||| ((w 2 1).toNat.toUInt64 <<< 32),
           (w 2 2).toNat.toUInt64 ||| ((w 2 3).toNat.toUInt64 <<< 32))) ∧
      (fsmChOh w ⟨6, by decide⟩ = 1 →
        ((w 1 18).toNat = splitModeU32 ∧ w 1 12 = Goldilocks.ofNat ((w 1 5).toNat % 2 ^ 32) ∧ w 1 13 = Goldilocks.ofNat ((w 1 5).toNat / 2 ^ 32)) ∨
        ((w 1 18).toNat = splitModeByte ∧ w 1 12 = Goldilocks.ofNat ((w 1 5).toNat % 256) ∧ w 1 13 = Goldilocks.ofNat ((w 1 5).toNat / 256)) ∨
        ((w 1 18).toNat = splitModeBit ∧ w 1 12 = Goldilocks.ofNat ((w 1 5).toNat % 2) ∧ w 1 13 = Goldilocks.ofNat ((w 1 5).toNat / 2))) ∧
      (fsmChOh w ⟨7, by decide⟩ = 1 →
        tape.b2Table (w 2 5).toNat =
          Blake2bDomain.whirNode.compressPair (tape.b2Table (w 2 0).toNat) (tape.b2Table (w 2 1).toNat)) ∧
      (fsmChOh w ⟨8, by decide⟩ = 1 →
        (∀ k : Fin 8, (w 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32) ∧
        (let pb := ((Goldilocks.ofNat 8).mul (w 2 5) |>.add (w 1 18)).toNat
         tape.packTable pb =
           ((w 0 0).toNat.toUInt64 ||| ((w 0 1).toNat.toUInt64 <<< 32),
            (w 0 2).toNat.toUInt64 ||| ((w 0 3).toNat.toUInt64 <<< 32)) ∧
         tape.packTable (pb + 1) =
           ((w 0 4).toNat.toUInt64 ||| ((w 0 5).toNat.toUInt64 <<< 32),
            (w 0 6).toNat.toUInt64 ||| ((w 0 7).toNat.toUInt64 <<< 32)))) ∧
      (fsmChOh w ⟨9, by decide⟩ = 1 →
        (w 1 19).toNat < 2 ∧
        (∀ k : Fin 8, (w 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32) ∧
        (let pb := (((Goldilocks.ofNat 8).mul (w 2 5)).add (w 1 18) |>.add (Goldilocks.ofNat 2)).toNat
         tape.packTable pb =
           ((w 0 0).toNat.toUInt64 ||| ((w 0 1).toNat.toUInt64 <<< 32),
            (w 0 2).toNat.toUInt64 ||| ((w 0 3).toNat.toUInt64 <<< 32)) ∧
         tape.packTable (pb + 1) =
           ((w 0 4).toNat.toUInt64 ||| ((w 0 5).toNat.toUInt64 <<< 32),
            (w 0 6).toNat.toUInt64 ||| ((w 0 7).toNat.toUInt64 <<< 32))) ∧
        (let hNode := (w 2 5).toNat
         let child := tape.b2Table (w 2 0).toNat
         let sibOff := if (w 1 19).toNat == 0 then 4 else 0
         let sib := packTableDigest tape.packTable (8 * hNode + sibOff)
         let (leftD, rightD) := if (w 1 19).toNat == 0 then (child, sib) else (sib, child)
         tape.b2Table hNode = Blake2bDomain.whirNode.compressPair leftD rightD)) ∧
      (fsmChOh w ⟨10, by decide⟩ = 1 →
        (w 0 5).toNat < 256 ∧ (w 0 6).toNat < 16 ∧
        (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat < memSize ∧
        mem (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩) ∧
      (fsmChOh w ⟨11, by decide⟩ = 1 →
        tape.dagRegs (w 1 18 + w 1 4).toNat = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩) ∧
      (fsmChOh w ⟨12, by decide⟩ = 1 →
        tape.dagRegs (w 1 18 + w 1 4).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)) :
    ∃ op : Nat, 19 ≤ op ∧ op < 39 ∧ w 1 17 = Goldilocks.ofNat op ∧
      let eCur : GoldilocksExt5 := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩
      let yCur : GoldilocksExt5 := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩
      let sCur : FsmState :=
        { step, st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6, e := eCur, y := yCur, mem }
      let entry : PhaseEntry := { op, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt }
      ∃ sNext : FsmState,
        fsmStep pubIo memSize tape entry sCur = some (Sum.inr sNext) ∧
        sNext.step = step + 1 ∧ sNext.st = nxt ∧
        w 1 7 = Goldilocks.ofNat (step + 1) ∧ w 1 8 = Goldilocks.ofNat nxt ∧
        w 1 10 = sNext.idx ∧ w 1 11 = sNext.j ∧ w 1 12 = sNext.a0 ∧ w 1 13 = sNext.a1 ∧
        (sNext.e =
          if op = 19 ∨ op = 22 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, Goldilocks.zero⟩
          else if op = 26 then ⟨Goldilocks.one, w 2 5, w 2 2, w 2 3, Goldilocks.zero⟩
          else if op = 28 then ⟨Goldilocks.one, w 2 5, w 2 1, ((w 2 2).sub (w 1 19)).mul inv2Base, Goldilocks.zero⟩
          else if op = 29 then ⟨w 0 1, (w 0 2).add Goldilocks.one, w 0 3, w 0 4, Goldilocks.zero⟩
          else if op = 31 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
          else if op = 32 then ⟨w 2 1, w 2 2, w 2 3, w 2 4, w 1 5⟩
          else if op = 37 then ⟨w 1 5, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
          else eCur) ∧
        (sNext.y =
          if op = 26 ∨ op = 28 then ⟨(w 2 5).add (Goldilocks.ofNat 26), w 2 6, w 2 7, w 2 8, w 2 9⟩
          else yCur) ∧
        (op = 21 → fsmChOh w ⟨2, by decide⟩ = 1 ∧ fsmChOh w ⟨10, by decide⟩ = 0 ∧
          sNext.mem = fun a => if a == (w 1 18).toNat then
            GoldilocksExt5.embed ((w 1 5).add (w 3 0)) else mem a) ∧
        (op = 29 → fsmChOh w ⟨2, by decide⟩ = 0 ∧ fsmChOh w ⟨10, by decide⟩ = 1 ∧
          sNext.mem = fun a => if a == (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat then
            ⟨Goldilocks.zero, w 0 1, w 0 2, w 0 3, w 0 4⟩ else mem a) ∧
        ((op ≠ 21 ∧ op ≠ 29) → fsmChOh w ⟨2, by decide⟩ = 0 ∧ fsmChOh w ⟨10, by decide⟩ = 0 ∧
          sNext.mem = mem) := by
  have _ := hwSt
  let oh := fsmChOh w
  have hohBool : ∀ k : Fin 20, oh k = 0 ∨ oh k = 1 := fun k => by
    have h0 : selFsmCh w * oh k * (oh k - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold fsmChResiduals
      exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsCh (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hTail : ∀ (i : Nat) (hi : i < 23),
      let ohSum := (List.finRange 20).foldl (fun acc k => acc + oh k) (0 : Goldilocks)
      let opVal := (List.finRange 20).foldl (fun acc k => acc + fieldOfNat (opChPubIo + k.val) * oh k) (0 : Goldilocks)
      let chMrg := oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩
      let a0Inc1 := oh ⟨4, by decide⟩ + oh ⟨5, by decide⟩
      let a0FromE0 := oh ⟨13, by decide⟩ + oh ⟨19, by decide⟩
      let keepA0 := (1 : Goldilocks) - oh ⟨2, by decide⟩ - a0Inc1 - oh ⟨6, by decide⟩ - chMrg -
        oh ⟨10, by decide⟩ - a0FromE0 - oh ⟨17, by decide⟩
      let chMemEn := oh ⟨2, by decide⟩ + oh ⟨10, by decide⟩
      ([ selFsmCh w * (ohSum - 1),
         selFsmCh w * (w 1 17 - opVal),
         selFsmCh w * (w 1 7 - (w 1 0 + 1)),
         selFsmCh w * (w 1 8 - w 3 1),
         selFsmCh w * ((1 : Goldilocks) - oh ⟨14, by decide⟩ - chMrg) * (w 1 10 - w 1 3),
         selFsmCh w * oh ⟨14, by decide⟩ * (w 1 10 - w 1 5),
         selFsmCh w * chMrg * (w 1 10 - (w 1 3 + 1)),
         selFsmCh w * ((1 : Goldilocks) - oh ⟨7, by decide⟩ - oh ⟨15, by decide⟩) * (w 1 11 - w 1 4),
         selFsmCh w * oh ⟨7, by decide⟩ * (w 1 11 - (w 1 4 - 1)),
         selFsmCh w * oh ⟨15, by decide⟩ * (w 1 11 - w 1 5),
         selFsmCh w * keepA0 * (w 1 12 - w 1 5),
         selFsmCh w * oh ⟨2, by decide⟩ * (w 1 12 - (w 1 5 + w 3 0)),
         selFsmCh w * a0Inc1 * (w 1 12 - (w 1 5 + 1)),
         selFsmCh w * chMrg * (w 1 12 - w 1 3),
         selFsmCh w * oh ⟨10, by decide⟩ * (w 1 12 - w 0 3),
         selFsmCh w * a0FromE0 * (w 1 12 - w 2 0),
         selFsmCh w * ((1 : Goldilocks) - oh ⟨6, by decide⟩ - oh ⟨10, by decide⟩ - oh ⟨16, by decide⟩) * (w 1 13 - w 1 6),
         selFsmCh w * oh ⟨10, by decide⟩ * (w 1 13 - (w 0 2 + 1)),
         selFsmCh w * oh ⟨16, by decide⟩ * (w 1 13 - w 1 5),
         selFsmCh w * chMemEn * ((w 1 0 - w 2 10) - (w 2 11 + fieldOfNat 256 * w 2 12 + fieldOfNat 65536 * w 2 13)),
         selFsmCh w * oh ⟨2, by decide⟩ * w 0 5,
         selFsmCh w * oh ⟨2, by decide⟩ * w 0 6,
         selFsmCh w * oh ⟨10, by decide⟩ * (w 0 0 - 1) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_
    unfold fsmChResiduals
    exact List.mem_append_right _ (List.getElem_mem hi)
  have hsum : ((List.finRange 20).map oh).sum = 1 := by
    rw [← gl_foldl_add_zero]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsCh (hTail 0 (by decide)))
  obtain ⟨kOp, hkOp1, hkOp0⟩ := gl_oneHot_unique (by decide) oh hohBool hsum
  have hoh_ev : ∀ k : Fin 20, oh k = if k = kOp then 1 else 0 := fun k => by
    by_cases h : k = kOp
    · subst h; simp [hkOp1]
    · simp [h, hkOp0 k h]
  have hwOp : w 1 17 = Goldilocks.ofNat (19 + kOp.val) := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsCh (hTail 1 (by decide)))
    rw [h0, gl_foldl_add_zero]
    have hs := gl_sum_eq_single kOp (fun k : Fin 20 => fieldOfNat (opChPubIo + k.val) * oh k) fun j hj => by
      rw [hkOp0 j hj]; apply toZMod_injective; simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_zero]
    rw [hs, hkOp1]
    apply toZMod_injective
    simp only [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, mul_one, toZMod_fieldOfNat, toZMod_ofNat]; rfl
  have hstepN : w 1 7 = Goldilocks.ofNat (step + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsCh (hTail 2 (by decide)))
    apply toZMod_injective
    rw [h, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hstN : w 1 8 = Goldilocks.ofNat nxt :=
    (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsCh (hTail 3 (by decide)))).trans hwNxt
  have hidxKeep : kOp ≠ ⟨14, by decide⟩ → kOp ≠ ⟨7, by decide⟩ → kOp ≠ ⟨9, by decide⟩ →
      w 1 10 = w 1 3 := fun h14 h7 h9 => by
    have h1 : selFsmCh w * ((1 : Goldilocks) - oh ⟨14, by decide⟩ - (oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩)) = 1 := by
      rw [hsCh, hkOp0 ⟨14, by decide⟩ (Ne.symm h14), hkOp0 ⟨7, by decide⟩ (Ne.symm h7),
        hkOp0 ⟨9, by decide⟩ (Ne.symm h9)]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hTail 4 (by decide)))
  have hjKeep : kOp ≠ ⟨7, by decide⟩ → kOp ≠ ⟨15, by decide⟩ → w 1 11 = w 1 4 := fun h7 h15 => by
    have h1 : selFsmCh w * ((1 : Goldilocks) - oh ⟨7, by decide⟩ - oh ⟨15, by decide⟩) = 1 := by
      rw [hsCh, hkOp0 ⟨7, by decide⟩ (Ne.symm h7), hkOp0 ⟨15, by decide⟩ (Ne.symm h15)]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hTail 7 (by decide)))
  have ha0Keep : kOp ≠ ⟨2, by decide⟩ → kOp ≠ ⟨4, by decide⟩ → kOp ≠ ⟨5, by decide⟩ →
      kOp ≠ ⟨6, by decide⟩ → kOp ≠ ⟨7, by decide⟩ → kOp ≠ ⟨9, by decide⟩ → kOp ≠ ⟨10, by decide⟩ →
      kOp ≠ ⟨13, by decide⟩ → kOp ≠ ⟨17, by decide⟩ → kOp ≠ ⟨19, by decide⟩ →
      w 1 12 = w 1 5 := fun h2 h4 h5 h6 h7 h9 h10 h13 h17 h19 => by
    have h1 : selFsmCh w * ((1 : Goldilocks) - oh ⟨2, by decide⟩ - (oh ⟨4, by decide⟩ + oh ⟨5, by decide⟩) -
        oh ⟨6, by decide⟩ - (oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩) - oh ⟨10, by decide⟩ -
        (oh ⟨13, by decide⟩ + oh ⟨19, by decide⟩) - oh ⟨17, by decide⟩) = 1 := by
      rw [hsCh, hkOp0 ⟨2, by decide⟩ (Ne.symm h2), hkOp0 ⟨4, by decide⟩ (Ne.symm h4),
        hkOp0 ⟨5, by decide⟩ (Ne.symm h5), hkOp0 ⟨6, by decide⟩ (Ne.symm h6),
        hkOp0 ⟨7, by decide⟩ (Ne.symm h7), hkOp0 ⟨9, by decide⟩ (Ne.symm h9),
        hkOp0 ⟨10, by decide⟩ (Ne.symm h10), hkOp0 ⟨13, by decide⟩ (Ne.symm h13),
        hkOp0 ⟨17, by decide⟩ (Ne.symm h17), hkOp0 ⟨19, by decide⟩ (Ne.symm h19)]
      decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hTail 10 (by decide)))
  have ha1Keep : kOp ≠ ⟨6, by decide⟩ → kOp ≠ ⟨10, by decide⟩ → kOp ≠ ⟨16, by decide⟩ →
      w 1 13 = w 1 6 := fun h6 h10 h16 => by
    have h1 : selFsmCh w * ((1 : Goldilocks) - oh ⟨6, by decide⟩ - oh ⟨10, by decide⟩ - oh ⟨16, by decide⟩) = 1 := by
      rw [hsCh, hkOp0 ⟨6, by decide⟩ (Ne.symm h6), hkOp0 ⟨10, by decide⟩ (Ne.symm h10),
        hkOp0 ⟨16, by decide⟩ (Ne.symm h16)]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hTail 16 (by decide)))
  have hadd_j : (w 1 18).add (w 1 4) = w 1 18 + w 1 4 := rfl
  have hadd_a1 : (w 1 18).add (w 1 6) = w 1 18 + w 1 6 := rfl
  have hNotLt19 : ∀ (op : Nat), 19 ≤ op →
      (op == opMLoadE) = false ∧ (op == opMLoadY) = false ∧ (op == opMStoreE) = false ∧
      (op == opMLoadA0) = false ∧ (op == opMLinMem) = false ∧ (op == opMStoreImm) = false ∧
      (op == opMRegLin) = false ∧ (op == opMHorner) = false ∧ (op == opMFoldPair) = false ∧
      (op == opMPwTerm) = false ∧ (op == opMYSq) = false ∧ (op == opMBrEq) = false ∧
      (op == opMrkLeafR0Even) = false ∧ (op == opMrkLeafR0Odd) = false ∧ (op == opMrkAssertE0) = false ∧
      (op == opMMulMem) = false ∧ (op == opMrkInv) = false ∧ (op == opFsmHaltAccept) = false ∧
      (op == opFsmRetA0) = false := fun op hop => by
    simp only [beq_eq_false_iff_ne, ne_eq, opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem,
      opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even,
      opMrkLeafR0Odd, opMrkAssertE0, opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0]
    omega
  refine ⟨19 + kOp.val, by omega, by omega, hwOp, ?_⟩
  have hnl := hNotLt19 (19 + kOp.val) (by omega)
  have hNoMem : kOp ≠ ⟨2, by decide⟩ → kOp ≠ ⟨10, by decide⟩ →
      fsmChOh w ⟨2, by decide⟩ = 0 ∧ fsmChOh w ⟨10, by decide⟩ = 0 := fun h2 h10 =>
    ⟨hkOp0 ⟨2, by decide⟩ (Ne.symm h2), hkOp0 ⟨10, by decide⟩ (Ne.symm h10)⟩
  fin_cases kOp
  · -- `19`: `OP_CH_PUB_IO`
    have hp := hRpc.1 hkOp1
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, Goldilocks.zero⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, beq_self_eq_true, hadd_j, hp]
  · -- `20`: `OP_CH_B2_CALL`
    obtain ⟨hf0, hisf, htlo, hdom, hb2⟩ := hRpc.2.1 hkOp1
    have hg1 : (decide ((w 1 19).toNat ≥ 2) || decide ((w 3 0).toNat ≥ 2) || decide ((w 1 18 + w 1 6).toNat ≥ 2 ^ 32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; exact ⟨⟨hf0, hisf⟩, htlo⟩
    have hg2 : (((w 3 0).toNat == 1) && decide ((w 2 0).toNat ≥ numBlake2bDomains)) = false := by
      by_cases h1 : (w 3 0).toNat = 1
      · simp [h1, not_le.mpr (hdom h1)]
      · simp [beq_false_of_ne h1]
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      beq_self_eq_true, show ((20 : Nat) == 19) = false from rfl, hadd_a1, hg1, hg2]
    rw [hb2]; simp only [beq_self_eq_true, ↓reduceIte]
  · -- `21`: `OP_CH_STORE_A0` (`MEM[p0] = [a0 + p2, 0..0]`, `a0' = a0 + p2`)
    have hAddrLt := hRpc.2.2.1 hkOp1
    have hs2 : selFsmCh w * oh ⟨2, by decide⟩ = 1 := by rw [hsCh, hoh_ev ⟨2, by decide⟩]; exact gl_mul_one_one
    have ha0N : w 1 12 = (w 1 5).add (w 3 0) :=
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs2 (hTail 11 (by decide)))
    let st21 : FsmState :=
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := (w 1 5).add (w 3 0), a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩,
        mem := fun a => if a == (w 1 18).toNat then GoldilocksExt5.embed ((w 1 5).add (w 3 0)) else mem a }
    have hStep21 : fsmStep pubIo memSize tape
        { op := 21, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt }
        { step, st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
          e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem } =
        some (Sum.inr st21) := by
      simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hNotLt19 21 (by decide), Bool.false_eq_true,
        opChPubIo, opChB2Call, opChStoreA0, beq_self_eq_true,
        show ((21 : Nat) == 19) = false from rfl,
        show ((21 : Nat) == 20) = false from rfl, not_le.mpr hAddrLt, st21]
    refine ⟨st21, hStep21, rfl, rfl, hstepN, hstN,
      hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ?_, ha1Keep (by decide) (by decide) (by decide),
      by simp only [st21, show ¬(21 = 19 ∨ 21 = 22) from by decide,
          show (21 : Nat) ≠ 26 from by decide, show (21 : Nat) ≠ 28 from by decide,
          show (21 : Nat) ≠ 29 from by decide, show (21 : Nat) ≠ 31 from by decide,
          show (21 : Nat) ≠ 32 from by decide, show (21 : Nat) ≠ 37 from by decide, ↓reduceIte],
      by simp only [st21, show ¬(21 = 26 ∨ 21 = 28) from by decide, ↓reduceIte],
      fun _ => ⟨hkOp1, hkOp0 ⟨10, by decide⟩ (by decide), rfl⟩,
      fun h => absurd h (by decide), fun h => absurd rfl h.1⟩
    dsimp only [st21]; exact ha0N
  · -- `22`: `OP_CH_B2_READ_OUT`
    obtain ⟨hl, hdl⟩ := hRpc.2.2.2.1 hkOp1
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, Goldilocks.zero⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, beq_self_eq_true, show ((22 : Nat) == 19) = false from rfl,
      show ((22 : Nat) == 20) = false from rfl, show ((22 : Nat) == 21) = false from rfl, not_le.mpr hl, hdl]
  · -- `23`: `OP_CH_PACK_VAL_PAIR`
    have hp := hRpc.2.2.2.2.1 hkOp1
    have hs4 : selFsmCh w * (oh ⟨4, by decide⟩ + oh ⟨5, by decide⟩) = 1 := by
      rw [hsCh, hoh_ev ⟨4, by decide⟩, hoh_ev ⟨5, by decide⟩]; decide
    have ha0N : w 1 12 = (w 1 5).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs4 (hTail 12 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := (w 1 5).add Goldilocks.one, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide), ha0N,
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, beq_self_eq_true,
      show ((23 : Nat) == 19) = false from rfl, show ((23 : Nat) == 20) = false from rfl,
      show ((23 : Nat) == 21) = false from rfl, show ((23 : Nat) == 22) = false from rfl, hp]
  · -- `24`: `OP_CH_PACK_U32_PAIR`
    obtain ⟨hl0, hh0, hl1, hh1, hp⟩ := hRpc.2.2.2.2.2.1 hkOp1
    have hs5 : selFsmCh w * (oh ⟨4, by decide⟩ + oh ⟨5, by decide⟩) = 1 := by
      rw [hsCh, hoh_ev ⟨4, by decide⟩, hoh_ev ⟨5, by decide⟩]; decide
    have ha0N : w 1 12 = (w 1 5).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs5 (hTail 12 (by decide)))
    have hg : (decide ((w 2 0).toNat ≥ 2 ^ 32) || decide ((w 2 1).toNat ≥ 2 ^ 32) ||
        decide ((w 2 2).toNat ≥ 2 ^ 32) || decide ((w 2 3).toNat ≥ 2 ^ 32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; exact ⟨⟨⟨hl0, hh0⟩, hl1⟩, hh1⟩
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := (w 1 5).add Goldilocks.one, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide), ha0N,
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, beq_self_eq_true,
      show ((24 : Nat) == 19) = false from rfl, show ((24 : Nat) == 20) = false from rfl,
      show ((24 : Nat) == 21) = false from rfl, show ((24 : Nat) == 22) = false from rfl,
      show ((24 : Nat) == 23) = false from rfl, hg, hp]
  · -- `25`: `OP_CH_SPLIT_U64`
    have hsp := hRpc.2.2.2.2.2.2.1 hkOp1
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 12, a1 := w 1 13,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide), rfl, rfl,
      by simp, by simp, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, beq_self_eq_true,
      show ((25 : Nat) == 19) = false from rfl, show ((25 : Nat) == 20) = false from rfl,
      show ((25 : Nat) == 21) = false from rfl, show ((25 : Nat) == 22) = false from rfl,
      show ((25 : Nat) == 23) = false from rfl, show ((25 : Nat) == 24) = false from rfl]
    rcases hsp with ⟨hm, ha0, ha1⟩ | ⟨hm, ha0, ha1⟩ | ⟨hm, ha0, ha1⟩
    · simp only [hm, splitModeU32, beq_self_eq_true, ↓reduceIte, ha0, ha1]
    · simp only [hm, splitModeU32, splitModeByte, show ((2 : Nat) == 1) = false from rfl,
        Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, ha0, ha1]
    · simp only [hm, splitModeU32, splitModeByte, splitModeBit, show ((3 : Nat) == 1) = false from rfl,
        show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, ha0, ha1]
  · -- `26`: `OP_CH_MRK_MERGE_INT` (`idx' = idx + 1`, `j' = j - 1`, `a0' = idx`, `Y'[0] = Y[0] + 26`)
    have hm := hRpc.2.2.2.2.2.2.2.1 hkOp1
    have hsMrg : selFsmCh w * (oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩) = 1 := by
      rw [hsCh, hoh_ev ⟨7, by decide⟩, hoh_ev ⟨9, by decide⟩]; decide
    have hs7 : selFsmCh w * oh ⟨7, by decide⟩ = 1 := by rw [hsCh, hoh_ev ⟨7, by decide⟩]; exact gl_mul_one_one
    have hidxN : w 1 10 = (w 1 3).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMrg (hTail 6 (by decide)))
    have hjN : w 1 11 = (w 1 4).sub Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs7 (hTail 8 (by decide)))
    have ha0N : w 1 12 = w 1 3 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMrg (hTail 13 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := (w 1 3).add Goldilocks.one, j := (w 1 4).sub Goldilocks.one,
              a0 := w 1 3, a1 := w 1 6,
              e := ⟨Goldilocks.one, w 2 5, w 2 2, w 2 3, Goldilocks.zero⟩,
              y := ⟨(w 2 5).add (Goldilocks.ofNat 26), w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0N, ha1Keep (by decide) (by decide) (by decide),
      by simp, by simp, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      beq_self_eq_true, show ((26 : Nat) == 19) = false from rfl, show ((26 : Nat) == 20) = false from rfl,
      show ((26 : Nat) == 21) = false from rfl, show ((26 : Nat) == 22) = false from rfl,
      show ((26 : Nat) == 23) = false from rfl, show ((26 : Nat) == 24) = false from rfl,
      show ((26 : Nat) == 25) = false from rfl]
    rw [hm]; simp only [beq_self_eq_true, ↓reduceIte]
  · -- `27`: `OP_CH_MRK_MERGE_SIB0` (`a0' = a0`, `pb = 8 * Y[0] + p0`)
    obtain ⟨hblt, hp0, hp1⟩ := hRpc.2.2.2.2.2.2.2.2.1 hkOp1
    have hws0 : tape.witSib step 0 = w 0 0 := hWitSib 0
    have hws1 : tape.witSib step 1 = w 0 1 := hWitSib 1
    have hws2 : tape.witSib step 2 = w 0 2 := hWitSib 2
    have hws3 : tape.witSib step 3 = w 0 3 := hWitSib 3
    have hws4 : tape.witSib step 4 = w 0 4 := hWitSib 4
    have hws5 : tape.witSib step 5 = w 0 5 := hWitSib 5
    have hws6 : tape.witSib step 6 = w 0 6 := hWitSib 6
    have hws7 : tape.witSib step 7 = w 0 7 := hWitSib 7
    have hg : (decide ((w 0 0).toNat ≥ 2 ^ 32) || decide ((w 0 1).toNat ≥ 2 ^ 32) ||
        decide ((w 0 2).toNat ≥ 2 ^ 32) || decide ((w 0 3).toNat ≥ 2 ^ 32) ||
        decide ((w 0 4).toNat ≥ 2 ^ 32) || decide ((w 0 5).toNat ≥ 2 ^ 32) ||
        decide ((w 0 6).toNat ≥ 2 ^ 32) || decide ((w 0 7).toNat ≥ 2 ^ 32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]
      exact ⟨⟨⟨⟨⟨⟨⟨hblt 0, hblt 1⟩, hblt 2⟩, hblt 3⟩, hblt 4⟩, hblt 5⟩, hblt 6⟩, hblt 7⟩
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, beq_self_eq_true, show ((27 : Nat) == 19) = false from rfl,
      show ((27 : Nat) == 20) = false from rfl, show ((27 : Nat) == 21) = false from rfl,
      show ((27 : Nat) == 22) = false from rfl, show ((27 : Nat) == 23) = false from rfl,
      show ((27 : Nat) == 24) = false from rfl, show ((27 : Nat) == 25) = false from rfl,
      show ((27 : Nat) == 26) = false from rfl, hws0, hws1, hws2, hws3, hws4, hws5, hws6, hws7,
      hg, hp0, hp1, Bool.and_self]
  · -- `28`: `OP_CH_MRK_MERGE_SIB1` (`idx' = idx + 1`, `a0' = idx`, `Y'[0] = Y[0] + 26`)
    obtain ⟨hbitLt, hblt, ⟨hp0, hp1⟩, hb2⟩ := hRpc.2.2.2.2.2.2.2.2.2.1 hkOp1
    have hsMrg : selFsmCh w * (oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩) = 1 := by
      rw [hsCh, hoh_ev ⟨7, by decide⟩, hoh_ev ⟨9, by decide⟩]; decide
    have hidxN : w 1 10 = (w 1 3).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMrg (hTail 6 (by decide)))
    have ha0N : w 1 12 = w 1 3 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMrg (hTail 13 (by decide)))
    have hws0 : tape.witSib step 0 = w 0 0 := hWitSib 0
    have hws1 : tape.witSib step 1 = w 0 1 := hWitSib 1
    have hws2 : tape.witSib step 2 = w 0 2 := hWitSib 2
    have hws3 : tape.witSib step 3 = w 0 3 := hWitSib 3
    have hws4 : tape.witSib step 4 = w 0 4 := hWitSib 4
    have hws5 : tape.witSib step 5 = w 0 5 := hWitSib 5
    have hws6 : tape.witSib step 6 = w 0 6 := hWitSib 6
    have hws7 : tape.witSib step 7 = w 0 7 := hWitSib 7
    have hg : (decide ((w 1 19).toNat ≥ 2) ||
        decide ((w 0 0).toNat ≥ 2 ^ 32) || decide ((w 0 1).toNat ≥ 2 ^ 32) ||
        decide ((w 0 2).toNat ≥ 2 ^ 32) || decide ((w 0 3).toNat ≥ 2 ^ 32) ||
        decide ((w 0 4).toNat ≥ 2 ^ 32) || decide ((w 0 5).toNat ≥ 2 ^ 32) ||
        decide ((w 0 6).toNat ≥ 2 ^ 32) || decide ((w 0 7).toNat ≥ 2 ^ 32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨hbitLt, hblt 0⟩, hblt 1⟩, hblt 2⟩, hblt 3⟩, hblt 4⟩, hblt 5⟩, hblt 6⟩, hblt 7⟩
    refine ⟨{ step := step + 1, st := nxt, idx := (w 1 3).add Goldilocks.one, j := w 1 4, a0 := w 1 3, a1 := w 1 6,
              e := ⟨Goldilocks.one, w 2 5, w 2 1, ((w 2 2).sub (w 1 19)).mul inv2Base, Goldilocks.zero⟩,
              y := ⟨(w 2 5).add (Goldilocks.ofNat 26), w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjKeep (by decide) (by decide), ha0N,
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, beq_self_eq_true, show ((28 : Nat) == 19) = false from rfl,
      show ((28 : Nat) == 20) = false from rfl, show ((28 : Nat) == 21) = false from rfl,
      show ((28 : Nat) == 22) = false from rfl, show ((28 : Nat) == 23) = false from rfl,
      show ((28 : Nat) == 24) = false from rfl, show ((28 : Nat) == 25) = false from rfl,
      show ((28 : Nat) == 26) = false from rfl, show ((28 : Nat) == 27) = false from rfl,
      hws0, hws1, hws2, hws3, hws4, hws5, hws6, hws7, hg]
    dsimp only at hb2 ⊢
    rw [hp0, hp1, hb2]
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  · -- `29`: `OP_CH_MRK_MARK_NODE` (`sV = w05 + 256*w06 < 4096`, `a0' = w03`, `a1' = w02 + 1`, `E' = [w01, w02+1, w03, w04, 0]`)
    obtain ⟨hb5, hb6, hAddrLt, hMemEq⟩ := hRpc.2.2.2.2.2.2.2.2.2.2.1 hkOp1
    have hs10 : selFsmCh w * oh ⟨10, by decide⟩ = 1 := by rw [hsCh, hoh_ev ⟨10, by decide⟩]; exact gl_mul_one_one
    have hact1 : w 0 0 = Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs10 (hTail 22 (by decide)))
    have ha0N : w 1 12 = w 0 3 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs10 (hTail 14 (by decide)))
    have ha1N : w 1 13 = (w 0 2).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs10 (hTail 17 (by decide)))
    have hsVLt : (w 0 5 + fieldOfNat 256 * w 0 6).toNat < 4096 := by
      have hord : 4096 < Goldilocks.order := by unfold Goldilocks.order; omega
      have h5z : (w 0 5).toZMod = ((w 0 5).toNat : ZMod Goldilocks.order) := by
        rw [← toZMod_ofNat, gl_ofNat_toNat]
      have h6z : (w 0 6).toZMod = ((w 0 6).toNat : ZMod Goldilocks.order) := by
        rw [← toZMod_ofNat, gl_ofNat_toNat]
      have h1 : w 0 5 + fieldOfNat 256 * w 0 6 = Goldilocks.ofNat ((w 0 5).toNat + 256 * (w 0 6).toNat) := by
        apply toZMod_injective
        rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat, h5z, h6z]
        push_cast; ring
      rw [h1, gl_toNat_ofNat_of_lt (by omega)]; omega
    have hadd_sv : (w 1 18).add (w 0 5 + fieldOfNat 256 * w 0 6) = w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6) := rfl
    have hg : (decide ((w 0 5 + fieldOfNat 256 * w 0 6).toNat ≥ 4096) ||
        decide ((w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat ≥ memSize)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; exact ⟨hsVLt, hAddrLt⟩
    have hwit10 := hWitS.1 hkOp1
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 0 3, a1 := (w 0 2).add Goldilocks.one,
              e := ⟨w 0 1, (w 0 2).add Goldilocks.one, w 0 3, w 0 4, Goldilocks.zero⟩,
              y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩,
              mem := fun a => if a == (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat then
                ⟨Goldilocks.zero, w 0 1, w 0 2, w 0 3, w 0 4⟩ else mem a },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0N, ha1N, by simp, by simp, fun h => absurd h (by decide),
      fun _ => ⟨hkOp0 ⟨2, by decide⟩ (by decide), hkOp1, rfl⟩, fun h => absurd rfl h.2⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, beq_self_eq_true,
      show ((29 : Nat) == 19) = false from rfl, show ((29 : Nat) == 20) = false from rfl,
      show ((29 : Nat) == 21) = false from rfl, show ((29 : Nat) == 22) = false from rfl,
      show ((29 : Nat) == 23) = false from rfl, show ((29 : Nat) == 24) = false from rfl,
      show ((29 : Nat) == 25) = false from rfl, show ((29 : Nat) == 26) = false from rfl,
      show ((29 : Nat) == 27) = false from rfl, show ((29 : Nat) == 28) = false from rfl,
      hwit10, hadd_sv, hg, hMemEq, hact1, bne_self_eq_false]
  · -- `30`: `OP_CH_DAG_PUSH`
    have hdp := hRpc.2.2.2.2.2.2.2.2.2.2.2.1 hkOp1
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, beq_self_eq_true,
      show ((30 : Nat) == 19) = false from rfl, show ((30 : Nat) == 20) = false from rfl,
      show ((30 : Nat) == 21) = false from rfl, show ((30 : Nat) == 22) = false from rfl,
      show ((30 : Nat) == 23) = false from rfl, show ((30 : Nat) == 24) = false from rfl,
      show ((30 : Nat) == 25) = false from rfl, show ((30 : Nat) == 26) = false from rfl,
      show ((30 : Nat) == 27) = false from rfl, show ((30 : Nat) == 28) = false from rfl,
      show ((30 : Nat) == 29) = false from rfl, hadd_j, hdp]
  · -- `31`: `OP_CH_DAG_POP`
    have hdp := hRpc.2.2.2.2.2.2.2.2.2.2.2.2 hkOp1
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, beq_self_eq_true,
      show ((31 : Nat) == 19) = false from rfl, show ((31 : Nat) == 20) = false from rfl,
      show ((31 : Nat) == 21) = false from rfl, show ((31 : Nat) == 22) = false from rfl,
      show ((31 : Nat) == 23) = false from rfl, show ((31 : Nat) == 24) = false from rfl,
      show ((31 : Nat) == 25) = false from rfl, show ((31 : Nat) == 26) = false from rfl,
      show ((31 : Nat) == 27) = false from rfl, show ((31 : Nat) == 28) = false from rfl,
      show ((31 : Nat) == 29) = false from rfl, show ((31 : Nat) == 30) = false from rfl, hadd_j, hdp]
  · -- `32`: `OP_CH_E_ROTATE`
    have hs13 : selFsmCh w * (oh ⟨13, by decide⟩ + oh ⟨19, by decide⟩) = 1 := by
      rw [hsCh, hoh_ev ⟨13, by decide⟩, hoh_ev ⟨19, by decide⟩]; decide
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs13 (hTail 15 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 2 0, a1 := w 1 6,
              e := ⟨w 2 1, w 2 2, w 2 3, w 2 4, w 1 5⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide), ha0N,
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      beq_self_eq_true, show ((32 : Nat) == 19) = false from rfl, show ((32 : Nat) == 20) = false from rfl,
      show ((32 : Nat) == 21) = false from rfl, show ((32 : Nat) == 22) = false from rfl,
      show ((32 : Nat) == 23) = false from rfl, show ((32 : Nat) == 24) = false from rfl,
      show ((32 : Nat) == 25) = false from rfl, show ((32 : Nat) == 26) = false from rfl,
      show ((32 : Nat) == 27) = false from rfl, show ((32 : Nat) == 28) = false from rfl,
      show ((32 : Nat) == 29) = false from rfl, show ((32 : Nat) == 30) = false from rfl,
      show ((32 : Nat) == 31) = false from rfl]
  · -- `33`: `OP_CH_MOV_IDX`
    have hs14 : selFsmCh w * oh ⟨14, by decide⟩ = 1 := by rw [hsCh, hoh_ev ⟨14, by decide⟩]; exact gl_mul_one_one
    have hidxN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs14 (hTail 5 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 5, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, beq_self_eq_true, show ((33 : Nat) == 19) = false from rfl,
      show ((33 : Nat) == 20) = false from rfl, show ((33 : Nat) == 21) = false from rfl,
      show ((33 : Nat) == 22) = false from rfl, show ((33 : Nat) == 23) = false from rfl,
      show ((33 : Nat) == 24) = false from rfl, show ((33 : Nat) == 25) = false from rfl,
      show ((33 : Nat) == 26) = false from rfl, show ((33 : Nat) == 27) = false from rfl,
      show ((33 : Nat) == 28) = false from rfl, show ((33 : Nat) == 29) = false from rfl,
      show ((33 : Nat) == 30) = false from rfl, show ((33 : Nat) == 31) = false from rfl,
      show ((33 : Nat) == 32) = false from rfl]
  · -- `34`: `OP_CH_MOV_J`
    have hs15 : selFsmCh w * oh ⟨15, by decide⟩ = 1 := by rw [hsCh, hoh_ev ⟨15, by decide⟩]; exact gl_mul_one_one
    have hjN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs15 (hTail 9 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 5, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjN,
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, beq_self_eq_true, show ((34 : Nat) == 19) = false from rfl,
      show ((34 : Nat) == 20) = false from rfl, show ((34 : Nat) == 21) = false from rfl,
      show ((34 : Nat) == 22) = false from rfl, show ((34 : Nat) == 23) = false from rfl,
      show ((34 : Nat) == 24) = false from rfl, show ((34 : Nat) == 25) = false from rfl,
      show ((34 : Nat) == 26) = false from rfl, show ((34 : Nat) == 27) = false from rfl,
      show ((34 : Nat) == 28) = false from rfl, show ((34 : Nat) == 29) = false from rfl,
      show ((34 : Nat) == 30) = false from rfl, show ((34 : Nat) == 31) = false from rfl,
      show ((34 : Nat) == 32) = false from rfl, show ((34 : Nat) == 33) = false from rfl]
  · -- `35`: `OP_CH_MOV_A1`
    have hs16 : selFsmCh w * oh ⟨16, by decide⟩ = 1 := by rw [hsCh, hoh_ev ⟨16, by decide⟩]; exact gl_mul_one_one
    have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs16 (hTail 18 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 5,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1N, by simp, by simp, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, beq_self_eq_true, show ((35 : Nat) == 19) = false from rfl,
      show ((35 : Nat) == 20) = false from rfl, show ((35 : Nat) == 21) = false from rfl,
      show ((35 : Nat) == 22) = false from rfl, show ((35 : Nat) == 23) = false from rfl,
      show ((35 : Nat) == 24) = false from rfl, show ((35 : Nat) == 25) = false from rfl,
      show ((35 : Nat) == 26) = false from rfl, show ((35 : Nat) == 27) = false from rfl,
      show ((35 : Nat) == 28) = false from rfl, show ((35 : Nat) == 29) = false from rfl,
      show ((35 : Nat) == 30) = false from rfl, show ((35 : Nat) == 31) = false from rfl,
      show ((35 : Nat) == 32) = false from rfl, show ((35 : Nat) == 33) = false from rfl,
      show ((35 : Nat) == 34) = false from rfl]
  · -- `36`: `OP_CH_WIT_A0`
    have hwit0 := hWitS.2 (hkOp0 ⟨10, by decide⟩ (by decide))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 12, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide), rfl,
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, opChWitA0, beq_self_eq_true,
      show ((36 : Nat) == 19) = false from rfl, show ((36 : Nat) == 20) = false from rfl,
      show ((36 : Nat) == 21) = false from rfl, show ((36 : Nat) == 22) = false from rfl,
      show ((36 : Nat) == 23) = false from rfl, show ((36 : Nat) == 24) = false from rfl,
      show ((36 : Nat) == 25) = false from rfl, show ((36 : Nat) == 26) = false from rfl,
      show ((36 : Nat) == 27) = false from rfl, show ((36 : Nat) == 28) = false from rfl,
      show ((36 : Nat) == 29) = false from rfl, show ((36 : Nat) == 30) = false from rfl,
      show ((36 : Nat) == 31) = false from rfl, show ((36 : Nat) == 32) = false from rfl,
      show ((36 : Nat) == 33) = false from rfl, show ((36 : Nat) == 34) = false from rfl,
      show ((36 : Nat) == 35) = false from rfl, hwit0]
  · -- `37`: `OP_CH_SET_E0`
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 1 5, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩,
              y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, opChWitA0, opChSetE0, beq_self_eq_true,
      show ((37 : Nat) == 19) = false from rfl, show ((37 : Nat) == 20) = false from rfl,
      show ((37 : Nat) == 21) = false from rfl, show ((37 : Nat) == 22) = false from rfl,
      show ((37 : Nat) == 23) = false from rfl, show ((37 : Nat) == 24) = false from rfl,
      show ((37 : Nat) == 25) = false from rfl, show ((37 : Nat) == 26) = false from rfl,
      show ((37 : Nat) == 27) = false from rfl, show ((37 : Nat) == 28) = false from rfl,
      show ((37 : Nat) == 29) = false from rfl, show ((37 : Nat) == 30) = false from rfl,
      show ((37 : Nat) == 31) = false from rfl, show ((37 : Nat) == 32) = false from rfl,
      show ((37 : Nat) == 33) = false from rfl, show ((37 : Nat) == 34) = false from rfl,
      show ((37 : Nat) == 35) = false from rfl, show ((37 : Nat) == 36) = false from rfl]
  · -- `38`: `OP_CH_GET_E0`
    have hs19 : selFsmCh w * (oh ⟨13, by decide⟩ + oh ⟨19, by decide⟩) = 1 := by
      rw [hsCh, hoh_ev ⟨13, by decide⟩, hoh_ev ⟨19, by decide⟩]; decide
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs19 (hTail 15 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 2 0, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide), ha0N,
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, opChWitA0, opChSetE0, opChGetE0, beq_self_eq_true,
      show ((38 : Nat) == 19) = false from rfl, show ((38 : Nat) == 20) = false from rfl,
      show ((38 : Nat) == 21) = false from rfl, show ((38 : Nat) == 22) = false from rfl,
      show ((38 : Nat) == 23) = false from rfl, show ((38 : Nat) == 24) = false from rfl,
      show ((38 : Nat) == 25) = false from rfl, show ((38 : Nat) == 26) = false from rfl,
      show ((38 : Nat) == 27) = false from rfl, show ((38 : Nat) == 28) = false from rfl,
      show ((38 : Nat) == 29) = false from rfl, show ((38 : Nat) == 30) = false from rfl,
      show ((38 : Nat) == 31) = false from rfl, show ((38 : Nat) == 32) = false from rfl,
      show ((38 : Nat) == 33) = false from rfl, show ((38 : Nat) == 34) = false from rfl,
      show ((38 : Nat) == 35) = false from rfl, show ((38 : Nat) == 36) = false from rfl,
      show ((38 : Nat) == 37) = false from rfl]

/-! ### 5.4 Master `WhirVerAir` Soundness Theorem (`whirVerAir_sound`) -/

/-- Vertex on the acyclic `TAG_FSM_EXEC` bus (`step, st, idx, j, a0, a1, E, Y`). -/
structure FsmExecVertex where
  step : Nat
  st   : Nat
  idx  : Goldilocks
  j    : Goldilocks
  a0   : Goldilocks
  a1   : Goldilocks
  e    : GoldilocksExt5
  y    : GoldilocksExt5
  deriving DecidableEq

def FsmExecVertex.init : FsmExecVertex :=
  { step := 0, st := 0, idx := Goldilocks.zero, j := Goldilocks.zero,
    a0 := Goldilocks.zero, a1 := Goldilocks.zero,
    e := GoldilocksExt5.zero, y := GoldilocksExt5.zero }

def FsmExecVertex.halt : FsmExecVertex :=
  { step := 0, st := fsmHaltSentinel, idx := Goldilocks.zero, j := Goldilocks.zero,
    a0 := Goldilocks.zero, a1 := Goldilocks.zero,
    e := GoldilocksExt5.zero, y := GoldilocksExt5.zero }

/-- Opaque RAM update step for one `WhirVerAir` FSM row `(u, v, w)` (handles ALL 5 memory-writing
opcodes: `s_FsmMathA` `OP_M_STORE_E` + `OP_M_STORE_IMM` (`w 2 16 + w 2 19 = 1`, both write `fo`),
`s_FsmMerkle` `LEAF_R0` (`w 2 14 + w 2 15 = 1`, writes `fo`), `s_FsmCh` `OP_CH_STORE_A0`
(`fsmChOh w 2 = 1`, writes `[a0 + p2, 0..0]` at `p0`), and `s_FsmCh` `OP_CH_MRK_MARK_NODE`
(`fsmChOh w 10 = 1`, writes `[0, w01..w04]` at `p0 + w05 + 256*w06`)). -/
def whirVerMemStep (_u : FsmExecVertex) (w : MacroRow Goldilocks)
    (acc : Nat → GoldilocksExt5) (a : Nat) : GoldilocksExt5 :=
  if selFsmMathA w == 1 && (w 2 16 + w 2 19) == 1 && (w 1 18 + w 1 19 * w 1 5).toNat == a then
    ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
  else if selFsmMerkle w == 1 && (w 2 14 + w 2 15) == 1 && (w 1 18 + w 1 19 * w 1 5).toNat == a then
    ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
  else if selFsmCh w == 1 && fsmChOh w ⟨2, by decide⟩ == 1 && (w 1 18).toNat == a then
    GoldilocksExt5.embed ((w 1 5).add (w 3 0))
  else if selFsmCh w == 1 && fsmChOh w ⟨10, by decide⟩ == 1 &&
      (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat == a then
    ⟨Goldilocks.zero, w 0 1, w 0 2, w 0 3, w 0 4⟩
  else acc a

/-- Flat header bindings for one `WhirVerAir` FSM execution row (`u → v` on macro-row `w`). -/
structure WhirVerRowHeader (cfg : WhirVerConfig) (u v : FsmExecVertex)
    (w : MacroRow Goldilocks) : Prop where
  hst_lt    : u.st < cfg.phaseTable.size
  hstep_lt  : u.step < 2 ^ 24
  hop_lt    : cfg.phaseTable[u.st]!.op < 39
  hnxt_lt   : cfg.phaseTable[u.st]!.nxt < fsmHaltSentinel
  hwStep    : w 1 0 = Goldilocks.ofNat u.step
  hwSt      : w 1 1 = Goldilocks.ofNat u.st
  hwIdx     : w 1 3 = u.idx
  hwJ       : w 1 4 = u.j
  hwA0      : w 1 5 = u.a0
  hwA1      : w 1 6 = u.a1
  hwe0      : w 2 0 = u.e.c0
  hwe1      : w 2 1 = u.e.c1
  hwe2      : w 2 2 = u.e.c2
  hwe3      : w 2 3 = u.e.c3
  hwe4      : w 2 4 = u.e.c4
  hwy0      : w 2 5 = u.y.c0
  hwy1      : w 2 6 = u.y.c1
  hwy2      : w 2 7 = u.y.c2
  hwy3      : w 2 8 = u.y.c3
  hwy4      : w 2 9 = u.y.c4
  hwOp      : w 1 17 = Goldilocks.ofNat cfg.phaseTable[u.st]!.op
  hwP0      : w 1 18 = cfg.phaseTable[u.st]!.p0
  hwP1      : w 1 19 = cfg.phaseTable[u.st]!.p1
  hwP2      : w 3 0 = cfg.phaseTable[u.st]!.p2
  hwNxt     : w 3 1 = Goldilocks.ofNat cfg.phaseTable[u.st]!.nxt
  hvStep_lt : v.step < Goldilocks.order
  hvSt_lt   : v.st < Goldilocks.order
  hwStepN   : w 1 7 = Goldilocks.ofNat v.step
  hwStN     : w 1 8 = Goldilocks.ofNat v.st
  hwIdxN    : w 1 10 = v.idx
  hwJN      : w 1 11 = v.j
  hwA0N     : w 1 12 = v.a0
  hwA1N     : w 1 13 = v.a1

/-- Flat RPC bus bindings for one `s_FsmCh` row (`op = 19..38`). -/
structure WhirVerChRpc (pubIo : PubIoMap) (memSize : Nat)
    (packTable : Nat → UInt64 × UInt64) (b2Table : Nat → Digest64)
    (dagRegs : Nat → GoldilocksExt5) (w : MacroRow Goldilocks) : Prop where
  rpc0 : fsmChOh w ⟨0, by decide⟩ = 1 →
    pubIo (w 1 18 + w 1 4).toNat = some (w 0 0, w 0 1, w 0 2, w 0 3)
  rpc1 : fsmChOh w ⟨1, by decide⟩ = 1 →
    (w 1 19).toNat < 2 ∧ (w 3 0).toNat < 2 ∧ (w 1 18 + w 1 6).toNat < 2 ^ 32 ∧
    ((w 3 0).toNat = 1 → (w 2 0).toNat < numBlake2bDomains) ∧
    b2Table (w 1 5).toNat =
      Blake2b.compress
        (if (w 3 0).toNat == 1 then blake2bDomainH0 (w 2 0).toNat else b2Table (w 2 0).toNat)
        (packTableBlock packTable (w 1 5).toNat)
        (w 1 18 + w 1 6).toNat.toUInt64 0 ((w 1 19).toNat == 1)
  rpc2 : fsmChOh w ⟨2, by decide⟩ = 1 → (w 1 18).toNat < memSize
  rpc3 : fsmChOh w ⟨3, by decide⟩ = 1 →
    (w 1 4).toNat < 4 ∧ digest64LaneLimbs (b2Table (w 1 5).toNat) (w 1 4).toNat = (w 0 0, w 0 1, w 0 2, w 0 3)
  rpc4 : fsmChOh w ⟨4, by decide⟩ = 1 →
    packTable (w 1 5).toNat = ((w 1 6).toNat.toUInt64, (w 2 0).toNat.toUInt64)
  rpc5 : fsmChOh w ⟨5, by decide⟩ = 1 →
    (w 2 0).toNat < 2 ^ 32 ∧ (w 2 1).toNat < 2 ^ 32 ∧ (w 2 2).toNat < 2 ^ 32 ∧ (w 2 3).toNat < 2 ^ 32 ∧
    packTable (w 1 5).toNat =
      ((w 2 0).toNat.toUInt64 ||| ((w 2 1).toNat.toUInt64 <<< 32),
       (w 2 2).toNat.toUInt64 ||| ((w 2 3).toNat.toUInt64 <<< 32))
  rpc6 : fsmChOh w ⟨6, by decide⟩ = 1 →
    ((w 1 18).toNat = splitModeU32 ∧ w 1 12 = Goldilocks.ofNat ((w 1 5).toNat % 2 ^ 32) ∧ w 1 13 = Goldilocks.ofNat ((w 1 5).toNat / 2 ^ 32)) ∨
    ((w 1 18).toNat = splitModeByte ∧ w 1 12 = Goldilocks.ofNat ((w 1 5).toNat % 256) ∧ w 1 13 = Goldilocks.ofNat ((w 1 5).toNat / 256)) ∨
    ((w 1 18).toNat = splitModeBit ∧ w 1 12 = Goldilocks.ofNat ((w 1 5).toNat % 2) ∧ w 1 13 = Goldilocks.ofNat ((w 1 5).toNat / 2))
  rpc7 : fsmChOh w ⟨7, by decide⟩ = 1 →
    b2Table (w 2 5).toNat =
      Blake2bDomain.whirNode.compressPair (b2Table (w 2 0).toNat) (b2Table (w 2 1).toNat)
  rpc8 : fsmChOh w ⟨8, by decide⟩ = 1 →
    (∀ k : Fin 8, (w 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32) ∧
    (let pb := ((Goldilocks.ofNat 8).mul (w 2 5) |>.add (w 1 18)).toNat
     packTable pb =
       ((w 0 0).toNat.toUInt64 ||| ((w 0 1).toNat.toUInt64 <<< 32),
        (w 0 2).toNat.toUInt64 ||| ((w 0 3).toNat.toUInt64 <<< 32)) ∧
     packTable (pb + 1) =
       ((w 0 4).toNat.toUInt64 ||| ((w 0 5).toNat.toUInt64 <<< 32),
        (w 0 6).toNat.toUInt64 ||| ((w 0 7).toNat.toUInt64 <<< 32)))
  rpc9 : fsmChOh w ⟨9, by decide⟩ = 1 →
    (w 1 19).toNat < 2 ∧
    (∀ k : Fin 8, (w 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32) ∧
    (let pb := (((Goldilocks.ofNat 8).mul (w 2 5)).add (w 1 18) |>.add (Goldilocks.ofNat 2)).toNat
     packTable pb =
       ((w 0 0).toNat.toUInt64 ||| ((w 0 1).toNat.toUInt64 <<< 32),
        (w 0 2).toNat.toUInt64 ||| ((w 0 3).toNat.toUInt64 <<< 32)) ∧
     packTable (pb + 1) =
       ((w 0 4).toNat.toUInt64 ||| ((w 0 5).toNat.toUInt64 <<< 32),
        (w 0 6).toNat.toUInt64 ||| ((w 0 7).toNat.toUInt64 <<< 32))) ∧
    (let hNode := (w 2 5).toNat
     let child := b2Table (w 2 0).toNat
     let sibOff := if (w 1 19).toNat == 0 then 4 else 0
     let sib := packTableDigest packTable (8 * hNode + sibOff)
     let (leftD, rightD) := if (w 1 19).toNat == 0 then (child, sib) else (sib, child)
     b2Table hNode = Blake2bDomain.whirNode.compressPair leftD rightD)
  rpc10 : fsmChOh w ⟨10, by decide⟩ = 1 →
    (w 0 5).toNat < 256 ∧ (w 0 6).toNat < 16 ∧
    (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat < memSize
  rpc11 : fsmChOh w ⟨11, by decide⟩ = 1 →
    dagRegs (w 1 18 + w 1 4).toNat = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩
  rpc12 : fsmChOh w ⟨12, by decide⟩ = 1 →
    dagRegs (w 1 18 + w 1 4).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩

/-- Per-chip witness dispatch for one `WhirVerAir` FSM row (`s_FsmMathA`, `s_FsmMathB`,
`s_FsmMerkle`, or `s_FsmCh`). -/
inductive WhirVerRowChip (pubIo : PubIoMap) (cfg : WhirVerConfig)
    (packTable : Nat → UInt64 × UInt64) (b2Table : Nat → Digest64)
    (dagRegs : Nat → GoldilocksExt5) (u v : FsmExecVertex)
    (w : MacroRow Goldilocks) : Prop where
  | mathA
      (hsMa : selFsmMathA w = 1) (hsMk0 : selFsmMerkle w = 0) (hsCh0 : selFsmCh w = 0)
      (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
        (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
        (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
      (hMaR : ∀ r ∈ fsmMathAResiduals w, r = Goldilocks.zero)
      (hMaAddr : (1 - w 1 2 = 1) → (w 1 18 + w 1 19 * w 1 5).toNat < cfg.memSize)
      (hve : v.e = (if cfg.phaseTable[u.st]!.op = 1 ∨ cfg.phaseTable[u.st]!.op = 3 ∨
          cfg.phaseTable[u.st]!.op = 5 ∨ cfg.phaseTable[u.st]!.op = 6 then u.e
        else ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩))
      (hvy : v.y = (if cfg.phaseTable[u.st]!.op = 1 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else u.y))
  | mathB
      (hsMb : selFsmMathB w = 1) (hsMa0 : selFsmMathA w = 0)
      (hsMk0 : selFsmMerkle w = 0) (hsCh0 : selFsmCh w = 0)
      (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
        (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
        (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
      (hMbR : ∀ r ∈ fsmMathBResiduals w, r = Goldilocks.zero)
      (hMbAddr : (w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1) →
        (w 1 18 + (w 2 14 + w 2 15 + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat < cfg.memSize)
      (hve : v.e = (if cfg.phaseTable[u.st]!.op = 10 ∨ cfg.phaseTable[u.st]!.op = 11 then u.e
        else ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩))
      (hvy : v.y = (if cfg.phaseTable[u.st]!.op = 10 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else u.y))
  | merkle
      (hsMk : selFsmMerkle w = 1) (hsMa0 : selFsmMathA w = 0) (hsCh0 : selFsmCh w = 0)
      (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
        (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
        (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
      (hMkR : ∀ r ∈ fsmMerkleResiduals w, r = Goldilocks.zero)
      (hMkAddr : (w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1) →
        (w 1 18 + w 1 19 * w 1 5).toNat < cfg.memSize)
      (hMkPack : w 2 15 = 1 → packTable (w 2 0).toNat = ((w 1 6).toNat.toUInt64, (w 2 19).toNat.toUInt64))
      (hve_y : cfg.phaseTable[u.st]!.op ≠ 17 →
        v.e = (if cfg.phaseTable[u.st]!.op = 13 then ⟨w 2 0 + 1, w 2 1, w 2 2, w 2 3, w 2 4⟩
               else if cfg.phaseTable[u.st]!.op = 15 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
               else if cfg.phaseTable[u.st]!.op = 16 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
               else u.e) ∧ v.y = u.y)
  | ch
      (hsCh : selFsmCh w = 1) (hsMa0 : selFsmMathA w = 0) (hsMk0 : selFsmMerkle w = 0)
      (hChR : ∀ r ∈ fsmChResiduals w, r = Goldilocks.zero)
      (hve : v.e = (if cfg.phaseTable[u.st]!.op = 19 ∨ cfg.phaseTable[u.st]!.op = 22 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, Goldilocks.zero⟩
        else if cfg.phaseTable[u.st]!.op = 26 then ⟨Goldilocks.one, w 2 5, w 2 2, w 2 3, Goldilocks.zero⟩
        else if cfg.phaseTable[u.st]!.op = 28 then ⟨Goldilocks.one, w 2 5, w 2 1, ((w 2 2).sub (w 1 19)).mul inv2Base, Goldilocks.zero⟩
        else if cfg.phaseTable[u.st]!.op = 29 then ⟨w 0 1, (w 0 2).add Goldilocks.one, w 0 3, w 0 4, Goldilocks.zero⟩
        else if cfg.phaseTable[u.st]!.op = 31 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
        else if cfg.phaseTable[u.st]!.op = 32 then ⟨w 2 1, w 2 2, w 2 3, w 2 4, w 1 5⟩
        else if cfg.phaseTable[u.st]!.op = 37 then ⟨w 1 5, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
        else u.e))
      (hvy : v.y = (if cfg.phaseTable[u.st]!.op = 26 ∨ cfg.phaseTable[u.st]!.op = 28 then ⟨(w 2 5).add (Goldilocks.ofNat 26), w 2 6, w 2 7, w 2 8, w 2 9⟩
        else u.y))
      (hRpc : WhirVerChRpc pubIo cfg.memSize packTable b2Table dagRegs w)

/-- Extracted `WhirVerAir` (`§8`, finalized `#1298`) execution trace bundle for `(pubIo, cfg)`.

**Explicit Proof Boundary:** This structure packages the row-level algebraic residuals
(`fsmMathA`, `fsmMathB`, `fsmMerkle`, `fsmCh`, Bank-0 `Ext5` FMA) together with the
bus-extracted invariants (`PhaseProgLut(2048)` bindings in `WhirVerRowHeader`, `TAG_FSM_EXEC`
DAG flow, coprocessor RPC relations `WhirVerChRpc` for `packTable`/`b2Table`/`dagRegs`, and
chronological `mem_consistent`). Extracting a `WhirVerAirTrace` directly from an accepting
`verifyWhirVerAirSection*` proof is an explicit proof boundary; conditioned on it,
`whirVerAir_sound` unconditionally proves `runWhirVerFsm cfg.phaseTable pubIo cfg.memSize (steps + 1) tape = some true`. -/
structure WhirVerAirTrace (pubIo : PubIoMap) (cfg : WhirVerConfig) where
  cfgValid  : cfg.isValid = true
  packTable : Nat → UInt64 × UInt64
  b2Table   : Nat → Digest64
  dagRegs   : Nat → GoldilocksExt5
  fsmRows   : List (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks)
  fsm_flow_init :
    edgeNetFlow (fsmRows.map fun e => (e.1, e.2.1)) FsmExecVertex.init = 1
  fsm_flow_halt :
    edgeNetFlow (fsmRows.map fun e => (e.1, e.2.1)) FsmExecVertex.halt = -1
  fsm_flow_mid :
    ∀ x, x ≠ FsmExecVertex.init → x ≠ FsmExecVertex.halt →
      edgeNetFlow (fsmRows.map fun e => (e.1, e.2.1)) x = 0
  fsmRows_valid : ∀ e ∈ fsmRows,
    WhirVerRowHeader cfg e.1 e.2.1 e.2.2 ∧
    WhirVerRowChip pubIo cfg packTable b2Table dagRegs e.1 e.2.1 e.2.2
  mem_consistent : ∀ (hist : List (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks))
      (u v : FsmExecVertex) (w : MacroRow Goldilocks),
      (u, v, w) ∈ fsmRows →
      (∀ e ∈ hist, e ∈ fsmRows ∧ e.1.step < u.step) →
      (∀ s < u.step, ∃ e ∈ hist, e.1.step = s) →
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
        memAt (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)

private def whirVerPrefix (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) : List (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks) :=
  (List.range i).map fun k =>
    (path.getD k FsmExecVertex.init, path.getD (k + 1) FsmExecVertex.halt, rowAt k)

private def whirVerMemAfter (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) : Nat → GoldilocksExt5 :=
  (whirVerPrefix path rowAt i).foldl (fun acc e => whirVerMemStep e.1 e.2.2 acc)
    (fun _ => GoldilocksExt5.zero)

private theorem whirVerMemAfter_zero (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks) :
    whirVerMemAfter path rowAt 0 = fun _ => GoldilocksExt5.zero := rfl

private theorem whirVerMemAfter_succ (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) (hi : i < path.length) :
    whirVerMemAfter path rowAt (i + 1) =
      whirVerMemStep (path[i]'hi) (rowAt i) (whirVerMemAfter path rowAt i) := by
  have hpre : whirVerPrefix path rowAt (i + 1) =
      whirVerPrefix path rowAt i ++
        [(path.getD i FsmExecVertex.init, path.getD (i + 1) FsmExecVertex.halt, rowAt i)] := by
    unfold whirVerPrefix
    rw [List.range_succ, List.map_append, List.map_singleton]
  unfold whirVerMemAfter
  rw [hpre, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getD_eq_getElem path FsmExecVertex.init hi]

private theorem whirVer_run_from {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {path : List FsmExecVertex} {memAt : Nat → Nat → GoldilocksExt5}
    (hst_ok : ∀ (i : Nat) (hi : i + 1 < path.length), path[i].st < table.size)
    (hpathLast : ∀ (hi : path.length - 1 < path.length),
      path[path.length - 1]'hi = FsmExecVertex.halt)
    (hstep_sim : ∀ (i : Nat) (hi : i + 1 < path.length),
      (∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) →
      let u := path[i]
      let sCur : FsmState :=
        { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
          e := u.e, y := u.y, mem := memAt i }
      fsmStep pubIo memSize tape table[u.st]! sCur = some (Sum.inl true) ∨
      (path[i + 1].step = i + 1 ∧
       fsmStep pubIo memSize tape table[u.st]! sCur = some (Sum.inr
         { step := path[i + 1].step, st := path[i + 1].st,
           idx := path[i + 1].idx, j := path[i + 1].j, a0 := path[i + 1].a0, a1 := path[i + 1].a1,
           e := path[i + 1].e, y := path[i + 1].y, mem := memAt (i + 1) }))) :
    ∀ (rem i : Nat) (hi : i + 2 + rem = path.length),
      (∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) →
      runWhirVerFsmFuel table pubIo memSize tape (rem + 1)
        { step := (path[i]'(by omega)).step, st := (path[i]'(by omega)).st,
          idx := (path[i]'(by omega)).idx, j := (path[i]'(by omega)).j,
          a0 := (path[i]'(by omega)).a0, a1 := (path[i]'(by omega)).a1,
          e := (path[i]'(by omega)).e, y := (path[i]'(by omega)).y, mem := memAt i } = some true := by
  intro rem
  induction rem with
  | zero =>
    intro i hi hsteps
    have hst_lt : (path[i]'(by omega)).st < table.size := hst_ok i (by omega)
    have hget : table[(path[i]'(by omega)).st]? = some (table[(path[i]'(by omega)).st]!) := by
      rw [Array.getElem?_eq_getElem hst_lt, getElem!_pos]
    rcases hstep_sim i (by omega) hsteps with hhalt | ⟨hst_nxt, _⟩
    · unfold runWhirVerFsmFuel; rw [hget]; dsimp only; rw [hhalt]
    · exfalso
      have hidx : i + 1 = path.length - 1 := by omega
      have hl : (path[i + 1]'(by omega)).step = 0 := by
        have h1 : path[i + 1]'(by omega) = path[path.length - 1]'(by omega) := by congr 1
        rw [h1, hpathLast (by omega)]; rfl
      omega
  | succ rem ih =>
    intro i hi hsteps
    have hst_lt : (path[i]'(by omega)).st < table.size := hst_ok i (by omega)
    have hget : table[(path[i]'(by omega)).st]? = some (table[(path[i]'(by omega)).st]!) := by
      rw [Array.getElem?_eq_getElem hst_lt, getElem!_pos]
    rcases hstep_sim i (by omega) hsteps with hhalt | ⟨hst_nxt, hnext⟩
    · unfold runWhirVerFsmFuel; rw [hget]; dsimp only; rw [hhalt]
    · unfold runWhirVerFsmFuel; rw [hget]; dsimp only; rw [hnext]; dsimp only
      exact ih (i + 1) (by omega) fun k hk =>
        if hki : k ≤ i then hsteps k hki else by
          have : k = i + 1 := by omega
          subst this; exact hst_nxt

private def whirVerTape {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (T : WhirVerAirTrace pubIo cfg) (rowAt : Nat → MacroRow Goldilocks) : FsmTape :=
  { witScalar := fun s =>
      if selFsmMerkle (rowAt s) == 1 then (rowAt s) 2 19
      else if selFsmCh (rowAt s) == 1 && fsmChOh (rowAt s) ⟨10, by decide⟩ == 1 then
        (rowAt s) 0 5 + fieldOfNat 256 * (rowAt s) 0 6
      else (rowAt s) 1 12
    witSib    := fun s k => (rowAt s) 0 ⟨k.val, by omega⟩
    packTable := T.packTable
    b2Table   := T.b2Table
    dagRegs   := T.dagRegs
    invWit    := fun s => ⟨(rowAt s) 0 0, (rowAt s) 0 1, (rowAt s) 0 2, (rowAt s) 0 3, (rowAt s) 0 4⟩ }

private theorem WhirVerRowHeader.ue_eq {cfg : WhirVerConfig} {u v : FsmExecVertex}
    {w : MacroRow Goldilocks} (hdr : WhirVerRowHeader cfg u v w) :
    u.e = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
  have h0 := hdr.hwe0; have h1 := hdr.hwe1; have h2 := hdr.hwe2; have h3 := hdr.hwe3; have h4 := hdr.hwe4
  cases he : u.e; simp [he] at h0 h1 h2 h3 h4; rw [h0, h1, h2, h3, h4]

private theorem WhirVerRowHeader.uy_eq {cfg : WhirVerConfig} {u v : FsmExecVertex}
    {w : MacroRow Goldilocks} (hdr : WhirVerRowHeader cfg u v w) :
    u.y = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
  have h0 := hdr.hwy0; have h1 := hdr.hwy1; have h2 := hdr.hwy2; have h3 := hdr.hwy3; have h4 := hdr.hwy4
  cases hy : u.y; simp [hy] at h0 h1 h2 h3 h4; rw [h0, h1, h2, h3, h4]

private theorem WhirVerRowHeader.entry_eq {cfg : WhirVerConfig} {u v : FsmExecVertex}
    {w : MacroRow Goldilocks} (hdr : WhirVerRowHeader cfg u v w) :
    cfg.phaseTable[u.st]! =
      { op := cfg.phaseTable[u.st]!.op, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt := cfg.phaseTable[u.st]!.nxt } := by
  have hp0 := hdr.hwP0; have hp1 := hdr.hwP1; have hp2 := hdr.hwP2
  cases he : cfg.phaseTable[u.st]!; simp [he] at hp0 hp1 hp2 ⊢; exact ⟨hp0.symm, hp1.symm, hp2.symm⟩

private theorem WhirVerRowHeader.sCur_eq {cfg : WhirVerConfig} {u v : FsmExecVertex}
    {w : MacroRow Goldilocks} (hdr : WhirVerRowHeader cfg u v w) (memCur : Nat → GoldilocksExt5) :
    ({ step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
       e := u.e, y := u.y, mem := memCur } : FsmState) =
    { step := u.step, st := u.st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
      e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem := memCur } := by
  rw [hdr.hwIdx, hdr.hwJ, hdr.hwA0, hdr.hwA1, hdr.ue_eq, hdr.uy_eq]

private theorem whirVerTape_witMk {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (T : WhirVerAirTrace pubIo cfg) (rowAt : Nat → MacroRow Goldilocks) (s : Nat)
    (hsMk : selFsmMerkle (rowAt s) = 1) :
    (whirVerTape T rowAt).witScalar s = (rowAt s) 2 19 := by
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  unfold whirVerTape; dsimp only
  simp only [hsMk, h1eq1, ↓reduceIte]

private theorem whirVerTape_witCh1 {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (T : WhirVerAirTrace pubIo cfg) (rowAt : Nat → MacroRow Goldilocks) (s : Nat)
    (hsMk0 : selFsmMerkle (rowAt s) = 0) (hsCh : selFsmCh (rowAt s) = 1)
    (h10 : fsmChOh (rowAt s) ⟨10, by decide⟩ = 1) :
    (whirVerTape T rowAt).witScalar s = (rowAt s) 0 5 + fieldOfNat 256 * (rowAt s) 0 6 := by
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (Ne.symm gl_one_ne_zero)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  unfold whirVerTape; dsimp only
  simp only [hsMk0, hsCh, h10, h0ne1, h1eq1, Bool.and_true, Bool.false_eq_true, ↓reduceIte]

private theorem whirVerTape_witCh0 {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (T : WhirVerAirTrace pubIo cfg) (rowAt : Nat → MacroRow Goldilocks) (s : Nat)
    (hsMk0 : selFsmMerkle (rowAt s) = 0) (hsCh : selFsmCh (rowAt s) = 1)
    (h10 : fsmChOh (rowAt s) ⟨10, by decide⟩ = 0) :
    (whirVerTape T rowAt).witScalar s = (rowAt s) 1 12 := by
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (Ne.symm gl_one_ne_zero)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  unfold whirVerTape; dsimp only
  simp only [hsMk0, hsCh, h10, h0ne1, h1eq1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem whirVerAir_step_mathA {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (w : MacroRow Goldilocks) (u v : FsmExecVertex)
    (memCur : Nat → GoldilocksExt5) (tape : FsmTape) (i : Nat)
    (hdr : WhirVerRowHeader cfg u v w) (hi_step : u.step = i)
    (hsMa : selFsmMathA w = 1) (hsMk0 : selFsmMerkle w = 0) (hsCh0 : selFsmCh w = 0)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hMaR : ∀ r ∈ fsmMathAResiduals w, r = Goldilocks.zero)
    (hMaOk : (1 - w 1 2 = 1) →
      (w 1 18 + w 1 19 * w 1 5).toNat < cfg.memSize ∧
      memCur (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩)
    (hve : v.e = (if cfg.phaseTable[u.st]!.op = 1 ∨ cfg.phaseTable[u.st]!.op = 3 ∨
        cfg.phaseTable[u.st]!.op = 5 ∨ cfg.phaseTable[u.st]!.op = 6 then u.e
      else ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩))
    (hvy : v.y = (if cfg.phaseTable[u.st]!.op = 1 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else u.y)) :
    v.step = i + 1 ∧
    fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } =
    some (Sum.inr
      { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
        e := v.e, y := v.y, mem := whirVerMemStep u w memCur }) := by
  have hord : fsmHaltSentinel < Goldilocks.order := by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (Ne.symm gl_one_ne_zero)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  have hue := hdr.ue_eq
  have huy := hdr.uy_eq
  have hentry_eq := hdr.entry_eq
  have hsCur_eq := hdr.sCur_eq memCur
  obtain ⟨op, hop7, hwOp', sN, hstep, hsN_step, hsN_st, hstepN, hstN, hidxN, hjN, ha0N, ha1N,
    heN, hyN, hwr25, hne25⟩ :=
    fsmMathA_row_sound w hsMa hFma hMaR u.step u.st cfg.phaseTable[u.st]!.nxt hdr.hstep_lt
      hdr.hwStep hdr.hwSt hdr.hwNxt pubIo cfg.memSize memCur hMaOk tape
  have hop_eq : cfg.phaseTable[u.st]!.op = op :=
    gl_ofNat_inj_of_lt (by have := hdr.hop_lt; omega) (by omega) (hdr.hwOp.symm.trans hwOp')
  have hvstep : v.step = i + 1 := by
    have := gl_ofNat_inj_of_lt hdr.hvStep_lt (by have := hdr.hstep_lt; omega) (hdr.hwStepN.symm.trans hstepN); omega
  have hvst : v.st = cfg.phaseTable[u.st]!.nxt :=
    gl_ofNat_inj_of_lt hdr.hvSt_lt (by have := hdr.hnxt_lt; omega) (hdr.hwStN.symm.trans hstN)
  have hmem_eq : sN.mem = whirVerMemStep u w memCur := by
    by_cases h25 : op = 2 ∨ op = 5
    · obtain ⟨hoh25, hsm⟩ := hwr25 h25
      rw [hsm]; funext a; unfold whirVerMemStep
      rw [hsMa, hoh25, h1eq1, Bool.true_and, Bool.true_and]
      by_cases ha : a = (w 1 18 + w 1 19 * w 1 5).toNat
      · simp only [beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm, ↓reduceIte]
      · simp only [beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha), Bool.false_eq_true, ↓reduceIte,
          hsMk0, hsCh0, h0ne1, Bool.false_and]
    · have hne : op ≠ 2 ∧ op ≠ 5 := ⟨fun h => h25 (Or.inl h), fun h => h25 (Or.inr h)⟩
      obtain ⟨hoh25, hsm⟩ := hne25 hne
      rw [hsm]; funext a; unfold whirVerMemStep
      rw [hsMa, hoh25, hsMk0, hsCh0]
      simp only [h1eq1, h0ne1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hvstep, ?_⟩
  rw [hentry_eq, hop_eq, hsCur_eq, hstep]; congr 2
  cases sN
  dsimp only at hsN_step hsN_st hidxN hjN ha0N ha1N heN hyN hmem_eq
  rw [FsmState.mk.injEq]
  refine ⟨by omega, hsN_st.trans hvst.symm, hidxN.symm.trans hdr.hwIdxN,
    hjN.symm.trans hdr.hwJN, ha0N.symm.trans hdr.hwA0N, ha1N.symm.trans hdr.hwA1N, ?_, ?_, hmem_eq⟩
  · rw [heN, hve, hop_eq, hue]
  · rw [hyN, hvy, hop_eq, huy]

private theorem whirVerAir_step_mathB {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (w : MacroRow Goldilocks) (u v : FsmExecVertex)
    (memCur : Nat → GoldilocksExt5) (tape : FsmTape) (i : Nat)
    (htblLe : cfg.phaseTable.size ≤ phaseLutSize)
    (hdr : WhirVerRowHeader cfg u v w) (hi_step : u.step = i)
    (hsMb : selFsmMathB w = 1) (hsMa0 : selFsmMathA w = 0) (hsMk0 : selFsmMerkle w = 0) (hsCh0 : selFsmCh w = 0)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hMbR : ∀ r ∈ fsmMathBResiduals w, r = Goldilocks.zero)
    (hMbOk : (w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1) →
      let isH := w 2 14 + w 2 15
      (w 1 18 + (isH + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat < cfg.memSize ∧
      memCur (w 1 18 + (isH + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat =
        ⟨isH * w 0 10 + w 2 16 * (w 0 0 + w 2 0) + w 2 17 * w 0 0,
         isH * w 0 11 + w 2 16 * (w 0 1 + w 2 1) + w 2 17 * w 0 1,
         isH * w 0 12 + w 2 16 * (w 0 2 + w 2 2) + w 2 17 * w 0 2,
         isH * w 0 13 + w 2 16 * (w 0 3 + w 2 3) + w 2 17 * w 0 3,
         isH * w 0 14 + w 2 16 * (w 0 4 + w 2 4) + w 2 17 * w 0 4⟩)
    (hve : v.e = (if cfg.phaseTable[u.st]!.op = 10 ∨ cfg.phaseTable[u.st]!.op = 11 then u.e
      else ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩))
    (hvy : v.y = (if cfg.phaseTable[u.st]!.op = 10 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else u.y)) :
    v.step = i + 1 ∧
    fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } =
    some (Sum.inr
      { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
        e := v.e, y := v.y, mem := whirVerMemStep u w memCur }) := by
  have hord : fsmHaltSentinel < Goldilocks.order := by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (Ne.symm gl_one_ne_zero)
  have hue := hdr.ue_eq
  have huy := hdr.uy_eq
  have hentry_eq := hdr.entry_eq
  have hsCur_eq := hdr.sCur_eq memCur
  obtain ⟨op, hop7, hop12, hwOp', sN, hstep, hsN_step, hsN_st_lt, hstepN, hstN, hidxN, hjN, ha0N, ha1N,
    heN, hyN, hmem_s⟩ :=
    fsmMathB_row_sound w hsMb hFma hMbR u.step u.st cfg.phaseTable[u.st]!.nxt hdr.hstep_lt
      (by have := hdr.hst_lt; unfold phaseLutSize Goldilocks.order at *; omega)
      (by have := hdr.hnxt_lt; omega)
      hdr.hwStep hdr.hwSt hdr.hwNxt pubIo cfg.memSize memCur hMbOk tape
  have hop_eq : cfg.phaseTable[u.st]!.op = op :=
    gl_ofNat_inj_of_lt (by have := hdr.hop_lt; omega) (by omega) (hdr.hwOp.symm.trans hwOp')
  have hvstep : v.step = i + 1 := by
    have := gl_ofNat_inj_of_lt hdr.hvStep_lt (by have := hdr.hstep_lt; omega) (hdr.hwStepN.symm.trans hstepN); omega
  have hvst : v.st = sN.st := gl_ofNat_inj_of_lt hdr.hvSt_lt hsN_st_lt (hdr.hwStN.symm.trans hstN)
  have hmem_eq : sN.mem = whirVerMemStep u w memCur := by
    rw [hmem_s]; funext a; unfold whirVerMemStep
    rw [hsMa0, hsMk0, hsCh0]
    simp only [h0ne1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hvstep, ?_⟩
  rw [hentry_eq, hop_eq, hsCur_eq, hstep]; congr 2
  cases sN
  dsimp only at hsN_step hvst hidxN hjN ha0N ha1N heN hyN hmem_eq
  rw [FsmState.mk.injEq]
  refine ⟨by omega, hvst.symm, hidxN.symm.trans hdr.hwIdxN, hjN.symm.trans hdr.hwJN,
    ha0N.symm.trans hdr.hwA0N, ha1N.symm.trans hdr.hwA1N, ?_, ?_, hmem_eq⟩
  · rw [heN, hve, hop_eq, hue]
  · rw [hyN, hvy, hop_eq, huy]

private theorem whirVerAir_step_merkle {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (w : MacroRow Goldilocks) (u v : FsmExecVertex)
    (memCur : Nat → GoldilocksExt5) (tape : FsmTape) (i : Nat)
    (hdr : WhirVerRowHeader cfg u v w) (hi_step : u.step = i)
    (hsMk : selFsmMerkle w = 1) (hsMa0 : selFsmMathA w = 0) (hsCh0 : selFsmCh w = 0)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hMkR : ∀ r ∈ fsmMerkleResiduals w, r = Goldilocks.zero)
    (hMkOk : (w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1) →
      let isR0 := w 2 14 + w 2 15
      (w 1 18 + w 1 19 * w 1 5).toNat < cfg.memSize ∧
      memCur (w 1 18 + w 1 19 * w 1 5).toNat =
        ⟨isR0 * w 0 10 + (w 2 17 + w 2 18) * w 0 5,
         isR0 * w 0 11 + (w 2 17 + w 2 18) * w 0 6,
         isR0 * w 0 12 + (w 2 17 + w 2 18) * w 0 7,
         isR0 * w 0 13 + (w 2 17 + w 2 18) * w 0 8,
         isR0 * w 0 14 + (w 2 17 + w 2 18) * w 0 9⟩)
    (hWitMk : tape.witScalar u.step = w 2 19)
    (hInvMk : tape.invWit u.step = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hMkPack : w 2 15 = 1 → tape.packTable (w 2 0).toNat = ((w 1 6).toNat.toUInt64, (w 2 19).toNat.toUInt64))
    (hve_y : cfg.phaseTable[u.st]!.op ≠ 17 →
      v.e = (if cfg.phaseTable[u.st]!.op = 13 then ⟨w 2 0 + 1, w 2 1, w 2 2, w 2 3, w 2 4⟩
             else if cfg.phaseTable[u.st]!.op = 15 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
             else if cfg.phaseTable[u.st]!.op = 16 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
             else u.e) ∧ v.y = u.y) :
    fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } = some (Sum.inl true) ∨
    (v.step = i + 1 ∧
     fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } =
     some (Sum.inr
      { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
        e := v.e, y := v.y, mem := whirVerMemStep u w memCur })) := by
  have hord : fsmHaltSentinel < Goldilocks.order := by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (Ne.symm gl_one_ne_zero)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  have hue := hdr.ue_eq
  have huy := hdr.uy_eq
  have hentry_eq := hdr.entry_eq
  have hsCur_eq := hdr.sCur_eq memCur
  obtain ⟨op, hop12, hop19, hwOp', hmkCase⟩ :=
    fsmMerkle_row_sound w hsMk hFma hMkR u.step u.st cfg.phaseTable[u.st]!.nxt hdr.hstep_lt
      (by have := hdr.hnxt_lt; omega) hdr.hwStep hdr.hwSt hdr.hwNxt
      pubIo cfg.memSize memCur hMkOk tape hWitMk hInvMk hMkPack
  have hop_eq : cfg.phaseTable[u.st]!.op = op :=
    gl_ofNat_inj_of_lt (by have := hdr.hop_lt; omega) (by omega) (hdr.hwOp.symm.trans hwOp')
  rcases hmkCase with ⟨rfl, _, _, _, _, _, _, _, hhalt⟩ |
                      ⟨hop_ne17, sN, hstep, hsN_step, hsN_st_lt, hstepN, hstN, hidxN, hjN, ha0N, ha1N, heN, hyN, hwrR0, hneR0⟩
  · left; rw [hentry_eq, hop_eq, hsCur_eq]; exact hhalt
  · right
    have hvstep : v.step = i + 1 := by
      have := gl_ofNat_inj_of_lt hdr.hvStep_lt (by have := hdr.hstep_lt; omega) (hdr.hwStepN.symm.trans hstepN); omega
    have hvst : v.st = sN.st := gl_ofNat_inj_of_lt hdr.hvSt_lt hsN_st_lt (hdr.hwStN.symm.trans hstN)
    have hmem_eq : sN.mem = whirVerMemStep u w memCur := by
      by_cases hr0 : op = 12 ∨ op = 13
      · obtain ⟨hr1, hsm⟩ := hwrR0 hr0
        rw [hsm]; funext a; unfold whirVerMemStep
        rw [hsMa0, hsMk, hr1]
        by_cases ha : a = (w 1 18 + w 1 19 * w 1 5).toNat
        · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm]
        · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha), hsCh0]
      · have hne : op ≠ 12 ∧ op ≠ 13 := ⟨fun h => hr0 (Or.inl h), fun h => hr0 (Or.inr h)⟩
        obtain ⟨hr0', hsm⟩ := hneR0 hne
        rw [hsm]; funext a; unfold whirVerMemStep
        rw [hsMa0, hsMk, hr0', hsCh0]
        simp only [h1eq1, h0ne1, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have ⟨hve, hvy⟩ := hve_y (by rw [hop_eq]; exact hop_ne17)
    refine ⟨hvstep, ?_⟩
    rw [hentry_eq, hop_eq, hsCur_eq, hstep]; congr 2
    cases sN
    dsimp only at hsN_step hvst hidxN hjN ha0N ha1N heN hyN hmem_eq
    rw [FsmState.mk.injEq]
    refine ⟨by omega, hvst.symm, hidxN.symm.trans hdr.hwIdxN, hjN.symm.trans hdr.hwJN,
      ha0N.symm.trans hdr.hwA0N, ha1N.symm.trans hdr.hwA1N, ?_, ?_, hmem_eq⟩
    · rw [heN, hve, hop_eq, hue]
    · rw [hyN, hvy, huy]

private theorem whirVerAir_step_ch {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (w : MacroRow Goldilocks) (u v : FsmExecVertex)
    (memCur : Nat → GoldilocksExt5) (tape : FsmTape) (i : Nat)
    (hdr : WhirVerRowHeader cfg u v w) (hi_step : u.step = i)
    (hsCh : selFsmCh w = 1) (hsMa0 : selFsmMathA w = 0) (hsMk0 : selFsmMerkle w = 0)
    (hChR : ∀ r ∈ fsmChResiduals w, r = Goldilocks.zero)
    (hWitCh :
      (fsmChOh w ⟨10, by decide⟩ = 1 → tape.witScalar u.step = w 0 5 + fieldOfNat 256 * w 0 6) ∧
      (fsmChOh w ⟨10, by decide⟩ = 0 → tape.witScalar u.step = w 1 12))
    (hSibCh : ∀ k : Fin 8, tape.witSib u.step k = w 0 ⟨k.val, by omega⟩)
    (hRpc : WhirVerChRpc pubIo cfg.memSize tape.packTable tape.b2Table tape.dagRegs w)
    (hMem10 : fsmChOh w ⟨10, by decide⟩ = 1 →
      memCur (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hve : v.e = (if cfg.phaseTable[u.st]!.op = 19 ∨ cfg.phaseTable[u.st]!.op = 22 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, Goldilocks.zero⟩
      else if cfg.phaseTable[u.st]!.op = 26 then ⟨Goldilocks.one, w 2 5, w 2 2, w 2 3, Goldilocks.zero⟩
      else if cfg.phaseTable[u.st]!.op = 28 then ⟨Goldilocks.one, w 2 5, w 2 1, ((w 2 2).sub (w 1 19)).mul inv2Base, Goldilocks.zero⟩
      else if cfg.phaseTable[u.st]!.op = 29 then ⟨w 0 1, (w 0 2).add Goldilocks.one, w 0 3, w 0 4, Goldilocks.zero⟩
      else if cfg.phaseTable[u.st]!.op = 31 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
      else if cfg.phaseTable[u.st]!.op = 32 then ⟨w 2 1, w 2 2, w 2 3, w 2 4, w 1 5⟩
      else if cfg.phaseTable[u.st]!.op = 37 then ⟨w 1 5, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
      else u.e))
    (hvy : v.y = (if cfg.phaseTable[u.st]!.op = 26 ∨ cfg.phaseTable[u.st]!.op = 28 then ⟨(w 2 5).add (Goldilocks.ofNat 26), w 2 6, w 2 7, w 2 8, w 2 9⟩
      else u.y)) :
    v.step = i + 1 ∧
    fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } =
    some (Sum.inr
      { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
        e := v.e, y := v.y, mem := whirVerMemStep u w memCur }) := by
  have hord : fsmHaltSentinel < Goldilocks.order := by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (Ne.symm gl_one_ne_zero)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  have hue := hdr.ue_eq
  have huy := hdr.uy_eq
  have hentry_eq := hdr.entry_eq
  have hsCur_eq := hdr.sCur_eq memCur
  obtain ⟨op, hop19, hop39, hwOp', sN, hstep, hsN_step, hsN_st, hstepN, hstN, hidxN, hjN,
    ha0N, ha1N, heN, hyN, hwr21, hwr29, hne2129⟩ :=
    fsmCh_row_sound w hsCh hChR u.step u.st cfg.phaseTable[u.st]!.nxt hdr.hstep_lt
      hdr.hwStep hdr.hwSt hdr.hwNxt pubIo cfg.memSize memCur tape hWitCh hSibCh
      ⟨hRpc.rpc0, hRpc.rpc1, hRpc.rpc2, hRpc.rpc3, hRpc.rpc4, hRpc.rpc5, hRpc.rpc6, hRpc.rpc7,
       hRpc.rpc8, hRpc.rpc9,
       fun h10 => let ⟨a, b, c⟩ := hRpc.rpc10 h10; ⟨a, b, c, hMem10 h10⟩,
       hRpc.rpc11, hRpc.rpc12⟩
  have hop_eq : cfg.phaseTable[u.st]!.op = op :=
    gl_ofNat_inj_of_lt (by have := hdr.hop_lt; omega) (by omega) (hdr.hwOp.symm.trans hwOp')
  have hvstep : v.step = i + 1 := by
    have := gl_ofNat_inj_of_lt hdr.hvStep_lt (by have := hdr.hstep_lt; omega) (hdr.hwStepN.symm.trans hstepN); omega
  have hvst : v.st = cfg.phaseTable[u.st]!.nxt :=
    gl_ofNat_inj_of_lt hdr.hvSt_lt (by have := hdr.hnxt_lt; omega) (hdr.hwStN.symm.trans hstN)
  have hmem_eq : sN.mem = whirVerMemStep u w memCur := by
    by_cases h21 : op = 21
    · obtain ⟨hoh2, hoh10, hsm⟩ := hwr21 h21
      rw [hsm]; funext a; unfold whirVerMemStep
      rw [hsMa0, hsMk0, hsCh, hoh2, hoh10]
      by_cases ha : a = (w 1 18).toNat
      · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm]
      · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha), Bool.and_false]
    · by_cases h29 : op = 29
      · obtain ⟨hoh2, hoh10, hsm⟩ := hwr29 h29
        rw [hsm]; funext a; unfold whirVerMemStep
        rw [hsMa0, hsMk0, hsCh, hoh2, hoh10]
        by_cases ha : a = (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat
        · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm, Bool.and_false]
        · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha), Bool.and_false]
      · obtain ⟨hoh2, hoh10, hsm⟩ := hne2129 ⟨h21, h29⟩
        rw [hsm]; funext a; unfold whirVerMemStep
        rw [hsMa0, hsMk0, hsCh, hoh2, hoh10]
        simp only [h1eq1, h0ne1, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hvstep, ?_⟩
  rw [hentry_eq, hop_eq, hsCur_eq, hstep]; congr 2
  cases sN
  dsimp only at hsN_step hsN_st hidxN hjN ha0N ha1N heN hyN hmem_eq
  rw [FsmState.mk.injEq]
  refine ⟨by omega, hsN_st.trans hvst.symm, hidxN.symm.trans hdr.hwIdxN,
    hjN.symm.trans hdr.hwJN, ha0N.symm.trans hdr.hwA0N, ha1N.symm.trans hdr.hwA1N, ?_, ?_, hmem_eq⟩
  · rw [heN, hve, hop_eq, hue]
  · rw [hyN, hvy, hop_eq, huy]

private theorem whirVerAir_step_sim {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (T : WhirVerAirTrace pubIo cfg) (htblLe : cfg.phaseTable.size ≤ phaseLutSize)
    (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (hrowAt_mem : ∀ (i : Nat) (hi : i + 1 < path.length),
      (path[i], path[i + 1], rowAt i) ∈ T.fsmRows)
    (i : Nat) (hi : i + 1 < path.length)
    (hsteps : ∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) :
    let u := path[i]
    let sCur : FsmState :=
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := whirVerMemAfter path rowAt i }
    fsmStep pubIo cfg.memSize (whirVerTape T rowAt) cfg.phaseTable[u.st]! sCur = some (Sum.inl true) ∨
    (path[i + 1].step = i + 1 ∧
     fsmStep pubIo cfg.memSize (whirVerTape T rowAt) cfg.phaseTable[u.st]! sCur = some (Sum.inr
       { step := path[i + 1].step, st := path[i + 1].st,
         idx := path[i + 1].idx, j := path[i + 1].j, a0 := path[i + 1].a0, a1 := path[i + 1].a1,
         e := path[i + 1].e, y := path[i + 1].y, mem := whirVerMemAfter path rowAt (i + 1) })) := by
  have hmem_i := hrowAt_mem i hi
  obtain ⟨hdr, hchip⟩ := T.fsmRows_valid _ hmem_i
  have hi_step : path[i].step = i := hsteps i (le_refl i)
  have hmc_all := T.mem_consistent (whirVerPrefix path rowAt i) path[i] path[i + 1] (rowAt i) hmem_i
    (fun e he => by
      rcases List.mem_map.mp he with ⟨k, hk, rfl⟩
      have hk_lt : k < i := List.mem_range.mp hk
      have hk1 : k + 1 < path.length := by omega
      simp only [List.getD_eq_getElem _ _ (by omega : k < path.length),
        List.getD_eq_getElem _ _ hk1]
      exact ⟨hrowAt_mem k hk1, by rw [hsteps k (by omega), hi_step]; exact hk_lt⟩)
    (fun s hs => by
      have hs_lt : s < i := by omega
      have hs1 : s + 1 < path.length := by omega
      refine ⟨(path[s]'(by omega), path[s + 1]'hs1, rowAt s), ?_, hsteps s (by omega)⟩
      refine List.mem_map.mpr ⟨s, List.mem_range.mpr hs_lt, ?_⟩
      simp [List.getD, List.getElem?_eq_getElem (by omega : s < path.length),
        List.getElem?_eq_getElem hs1])
  dsimp only
  rw [whirVerMemAfter_succ path rowAt i (by omega)]
  cases hchip with
  | mathA hsMa hsMk0 hsCh0 hFma hMaR hMaAddr hve hvy =>
    exact Or.inr (whirVerAir_step_mathA (rowAt i) path[i] path[i + 1]
      (whirVerMemAfter path rowAt i) (whirVerTape T rowAt) i hdr hi_step
      hsMa hsMk0 hsCh0 hFma hMaR (fun hEn => ⟨hMaAddr hEn, hmc_all.1 hsMa hEn⟩) hve hvy)
  | mathB hsMb hsMa0 hsMk0 hsCh0 hFma hMbR hMbAddr hve hvy =>
    exact Or.inr (whirVerAir_step_mathB (rowAt i) path[i] path[i + 1]
      (whirVerMemAfter path rowAt i) (whirVerTape T rowAt) i htblLe hdr hi_step
      hsMb hsMa0 hsMk0 hsCh0 hFma hMbR (fun hEn => ⟨hMbAddr hEn, hmc_all.2.1 hsMb hEn⟩) hve hvy)
  | merkle hsMk hsMa0 hsCh0 hFma hMkR hMkAddr hMkPack hve_y =>
    exact whirVerAir_step_merkle (rowAt i) path[i] path[i + 1]
      (whirVerMemAfter path rowAt i) (whirVerTape T rowAt) i hdr hi_step
      hsMk hsMa0 hsCh0 hFma hMkR (fun hEn => ⟨hMkAddr hEn, hmc_all.2.2.1 hsMk hEn⟩)
      (by rw [hi_step]; exact whirVerTape_witMk T rowAt i hsMk)
      (by dsimp only [whirVerTape]; rw [hi_step])
      hMkPack hve_y
  | ch hsCh hsMa0 hsMk0 hChR hve hvy hRpc =>
    exact Or.inr (whirVerAir_step_ch (rowAt i) path[i] path[i + 1]
      (whirVerMemAfter path rowAt i) (whirVerTape T rowAt) i hdr hi_step
      hsCh hsMa0 hsMk0 hChR
      ⟨fun h10 => by rw [hi_step]; exact whirVerTape_witCh1 T rowAt i hsMk0 hsCh h10,
       fun h10 => by rw [hi_step]; exact whirVerTape_witCh0 T rowAt i hsMk0 hsCh h10⟩
      (fun k => by dsimp only [whirVerTape]; rw [hi_step])
      hRpc (fun h10 => hmc_all.2.2.2 hsCh h10) hve hvy)

/-- **Master `WhirVerAir` (`§8`) Soundness Theorem (`whirVerAir_sound`):**
From ANY satisfying `WhirVerAirTrace pubIo cfg` (derived from `WhirVerAir` polynomial constraints,
`PhaseProgLut(1024)`, `s_DagAuth` + `s_E`, and `LogUp-GKR` bus balance), there ALWAYS exists a
concrete witness tape `tape : FsmTape` and finite step count `steps : Nat` such that the executable
`WhirVerFsm` interpreter accepts:
`runWhirVerFsm cfg.phaseTable pubIo cfg.memSize (steps + 1) tape = some true`! -/
theorem whirVerAir_sound {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (T : WhirVerAirTrace pubIo cfg) :
    ∃ (tape : FsmTape) (steps : Nat),
      runWhirVerFsm cfg.phaseTable pubIo cfg.memSize (steps + 1) tape = some true := by
  have htblLe : cfg.phaseTable.size ≤ phaseLutSize := by
    have h := T.cfgValid
    unfold WhirVerConfig.isValid at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  let edges := T.fsmRows.map fun e => (e.1, e.2.1)
  have hnosink : ∀ e ∈ edges, e.1 ≠ FsmExecVertex.halt := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hmem, rfl⟩
    have hst : u.st < cfg.phaseTable.size := (T.fsmRows_valid _ hmem).1.hst_lt
    intro heq
    have hst_eq : u.st = fsmHaltSentinel := congrArg FsmExecVertex.st heq
    unfold fsmHaltSentinel pcHaltSentinel phaseLutSize at *; omega
  have hne : FsmExecVertex.init ≠ FsmExecVertex.halt := by
    intro h; have := congrArg FsmExecVertex.st h
    dsimp [FsmExecVertex.init, FsmExecVertex.halt, fsmHaltSentinel, pcHaltSentinel] at this; omega
  obtain ⟨path, hhead, hlast, hpath⟩ :=
    dag_flow_extract_path edges.length edges FsmExecVertex.init FsmExecVertex.halt
      (le_refl _) hne hnosink T.fsm_flow_init T.fsm_flow_halt T.fsm_flow_mid
  classical
  have hrow_ex : ∀ (i : Nat) (hi : i + 1 < path.length),
      ∃ w : MacroRow Goldilocks, (path[i], path[i + 1], w) ∈ T.fsmRows := by
    intro i hi
    rcases List.mem_map.mp (hpath i hi) with ⟨⟨u, v, w⟩, hmem, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨w, hmem⟩
  let rowAt (i : Nat) : MacroRow Goldilocks :=
    if hi : i + 1 < path.length then Classical.choose (hrow_ex i hi) else fun _ _ => 0
  have hrowAt_mem : ∀ (i : Nat) (hi : i + 1 < path.length),
      (path[i], path[i + 1], rowAt i) ∈ T.fsmRows := fun i hi => by
    simp only [rowAt, hi, ↓reduceDIte]
    exact Classical.choose_spec (hrow_ex i hi)
  have hlen_ge2 : 2 ≤ path.length := by
    cases path with
    | nil => simp at hhead
    | cons p0 ps =>
      cases ps with
      | nil => exact absurd ((Option.some.inj hhead).symm.trans (Option.some.inj hlast)) hne
      | cons _ _ => simp
  have hpath0 : path[0]'(by omega) = FsmExecVertex.init := by
    cases path with
    | nil => simp at hhead
    | cons p0 ps => exact Option.some.inj hhead
  have hpathLast : ∀ (hi : path.length - 1 < path.length),
      path[path.length - 1]'hi = FsmExecVertex.halt := fun hi => by
    have h1 : path.getLast? = some (path[path.length - 1]'hi) := by
      rw [List.getLast?_eq_getElem?]; simp [List.getElem?_eq_getElem hi]
    exact Option.some.inj (h1.symm.trans hlast)
  refine ⟨whirVerTape T rowAt, path.length - 2, ?_⟩
  unfold runWhirVerFsm
  have h0 := whirVer_run_from (fun i hi => (T.fsmRows_valid _ (hrowAt_mem i hi)).1.hst_lt)
    hpathLast (whirVerAir_step_sim T htblLe path rowAt hrowAt_mem)
    (path.length - 2) 0 (by omega) (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rw [hpath0]; rfl)
  have hst0 :
      ({ step := (path[0]'(by omega)).step, st := (path[0]'(by omega)).st,
         idx := (path[0]'(by omega)).idx, j := (path[0]'(by omega)).j,
         a0 := (path[0]'(by omega)).a0, a1 := (path[0]'(by omega)).a1,
         e := (path[0]'(by omega)).e, y := (path[0]'(by omega)).y,
         mem := whirVerMemAfter path rowAt 0 } : FsmState) = FsmState.init := by
    rw [hpath0, whirVerMemAfter_zero]
    rfl
  rw [hst0] at h0
  exact h0

/-! ### 5.5 Top-Level Path I Compositional Soundness Theorems (`Hop 4` / `Hop 4a` / `Hop 4b` → `Hop 3`) -/

/-- **Compositional `Hop 4` → `Hop 3` Bound Soundness (`hop4_air_implies_verifyBoundHop3Transparent`):**
Composes `whirVerAir_sound` (`WhirVerAirTrace` → accepting `runWhirVerFsm`) with an explicit
schedule-refinement hypothesis `hScheduleSound` stating that accepting execution of `cfg`
certifies a valid `Hop 3` `F9 04` envelope for `(hop3Params, hop3Cfg, innerVk, claim, hop3Vk)`,
and unpacks the resulting `verifyBoundHop3TransparentForProgWith` acceptance into `root_0` equality
plus unmodified `Cryptix.CertiWHIR.verifyTransparentMultiWith`.

**Scope:** Proves the `WhirVerAir` trace → `WhirVerFsm` → unpacked `Hop 3` WHIR composition;
proving `hScheduleSound` for the concrete compiled `WhirVerTables` schedule and extracting `T`
from a raw verified `Hop 4` proof remain explicit proof boundaries. -/
theorem hop4_air_implies_verifyBoundHop3Transparent
    {H : WhirHashOracle} {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64}
    (T : WhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) cfg)
    (hScheduleSound : ∀ tape maxSteps,
      runWhirVerFsm cfg.phaseTable (hop4PubIoMap innerVk claim hop3Vk) cfg.memSize maxSteps tape = some true →
      hop3VkDigest64With H hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith H hop3Cfg hop3Params innerVk claim hop3Env = true) :
    hop3VkDigest64With H hop3Params innerVk = hop3Vk ∧
    ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      verifyBoundHop3TransparentForProgWith H hop3Cfg hop3Params innerVk claim hop3Env = true ∧
      unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
      verifyAirSectionTransparentWith H hop3Params
        (hop3PubIoBytes innerVk claim)
        (hop3SignedPubEntries hop3Cfg innerVk claim) airSection = some outer ∧
      extractWhirRoot0 whirBody = some outer.root0 ∧
      Cryptix.CertiWHIR.verifyTransparentMultiWith H hop3Params outer.zWhir outer.targets whirBody = true := by
  obtain ⟨tape, steps, hrun⟩ := whirVerAir_sound T
  obtain ⟨hvk, hop3Env, hhop3⟩ := hScheduleSound tape (steps + 1) hrun
  unfold verifyBoundHop3TransparentForProgWith at hhop3
  rcases Option.isSome_iff_exists.mp hhop3 with ⟨_, hrun3⟩
  by_cases hg : hop3Params.mode != .transparent || !hop3Params.shapeValid ||
      hop3Params.numCols != 20 || !hop3Cfg.isValid
  · simp [hg] at hrun3
  simp only [hg, Bool.false_eq_true, ↓reduceIte] at hrun3
  rcases Option.bind_eq_some_iff.mp hrun3 with ⟨⟨airSection, whirBody⟩, hunp, hrun3⟩
  rcases Option.bind_eq_some_iff.mp hrun3 with ⟨outer, hair, hrun3⟩
  rcases Option.bind_eq_some_iff.mp hrun3 with ⟨whirRoot0, hroot, hrun3⟩
  by_cases hreq : whirRoot0 != outer.root0
  · simp [hreq] at hrun3
  simp only [hreq, Bool.false_eq_true, ↓reduceIte] at hrun3
  by_cases hwhir : !(Cryptix.CertiWHIR.verifyTransparentMultiWith H hop3Params outer.zWhir outer.targets whirBody)
  · simp [hwhir] at hrun3
  simp only [bne_iff_ne, Bool.not_eq_true', Decidable.not_not] at hreq hwhir
  refine ⟨hvk, hop3Env, airSection, whirBody, outer, ?_, hunp, hair, ?_, ?_⟩
  · unfold verifyBoundHop3TransparentForProgWith
    simp [hg, hunp, hair, hroot, hreq, hwhir]
  · rw [hroot, hreq]
  · cases hw : Cryptix.CertiWHIR.verifyTransparentMultiWith H hop3Params outer.zWhir outer.targets whirBody <;>
      simp_all

/-- **Compositional `Hop 4` → `Cryptix.CertiWHIR.verifyTransparentMulti` Soundness:**
Specializes `hop4_air_implies_verifyBoundHop3Transparent` to `blake2bWhirOracle`, conditioned on
an extracted `WhirVerAirTrace` `T` and schedule-refinement hypothesis `hScheduleSound`. -/
theorem hop4_air_implies_verifyTransparentMulti
    {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64}
    (T : WhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) cfg)
    (hScheduleSound : ∀ tape maxSteps,
      runWhirVerFsm cfg.phaseTable (hop4PubIoMap innerVk claim hop3Vk) cfg.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg hop3Params innerVk claim hop3Env = true) :
    hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
    ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
      Cryptix.CertiWHIR.verifyTransparentMulti hop3Params zWhir targets hop3Body = true := by
  obtain ⟨hvk, _, _, whirBody, outer, _, _, _, _, hwhir⟩ :=
    hop4_air_implies_verifyBoundHop3Transparent (H := blake2bWhirOracle) T hScheduleSound
  exact ⟨hvk, whirBody, outer.zWhir, outer.targets, hwhir⟩

/-- **Compositional 2-Hop Bridge Soundness (`Hop 4b m_4=23 ZK → Hop 4a m=24 Trans → Hop 3`, `#1295`/`#1298`):**
Composes `whirVerAir_sound` on `T4b` (binding BOTH `hop3Vk` on `TAG_PUB_IO(8..11)` AND `hop4aVk` on
`TAG_PUB_IO(12..15)` via `hop4PubIoMapOpt`) with explicit schedule-refinement hypotheses
`h4bSound` (supplying the accepted `Hop 4a` proof and its extracted `WhirVerAirTrace` `T4a`) and
`h4aSound` to yield `Cryptix.CertiWHIR.verifyTransparentMulti` acceptance at `Hop 3`. -/
theorem hop4_bridge_zk_implies_verifyTransparentMulti
    {preset : Hop4Preset} {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {cfg4b cfg4a : WhirVerConfig} {innerVk claim hop3Vk hop4aVk : Digest64}
    (T4b : WhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) cfg4b)
    (h4bSound : ∀ tape maxSteps,
      runWhirVerFsm cfg4b.phaseTable (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) cfg4b.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
      ∃ (hop4aEnv : ByteArray) (_ : WhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) cfg4a),
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
          (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true)
    (h4aSound : ∀ tape maxSteps,
      runWhirVerFsm cfg4a.phaseTable (hop4PubIoMap innerVk claim hop3Vk) cfg4a.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg hop3Params innerVk claim hop3Env = true) :
    hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
    hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
    (∃ hop4aEnv : ByteArray,
      verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
        (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true) ∧
    ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
      Cryptix.CertiWHIR.verifyTransparentMulti hop3Params zWhir targets hop3Body = true := by
  obtain ⟨tape4b, steps4b, hrun4b⟩ := whirVerAir_sound T4b
  obtain ⟨h3vk, h4avk, hop4aEnv, T4a, h4aAccept⟩ := h4bSound tape4b (steps4b + 1) hrun4b
  obtain ⟨_, hop3Body, zWhir, targets, h3whir⟩ :=
    hop4_air_implies_verifyTransparentMulti T4a h4aSound
  exact ⟨h3vk, h4avk, ⟨hop4aEnv, h4aAccept⟩, hop3Body, zWhir, targets, h3whir⟩

/-- **Compositional `CoreChipAir` v2 `Hop 4` → `verifyTransparentMulti` Soundness:**
Composes `microVm_air_sound` on an extracted `CoreChipAirV2Trace` `T` with an explicit
ROM-refinement hypothesis `hProgSound` for `prog`. -/
theorem hop4_core_air_implies_verifyTransparentMulti
    {hop3Params : WhirParams} {hop3Cfg cfg : CoreProgramConfig}
    {prog : Array VmInstr} {innerVk claim hop3Vk : Digest64}
    (T : CoreChipAirV2Trace prog (hop4PubIoMap innerVk claim hop3Vk) cfg)
    (hProgSound : ∀ tape maxSteps,
      runMicroVm prog (hop4PubIoMap innerVk claim hop3Vk) cfg.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg hop3Params innerVk claim hop3Env = true) :
    hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
    ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
      Cryptix.CertiWHIR.verifyTransparentMulti hop3Params zWhir targets hop3Body = true := by
  obtain ⟨tape, steps, hrun⟩ := microVm_air_sound T
  obtain ⟨hvk, hop3Env, hhop3⟩ := hProgSound tape (steps + 1) hrun
  unfold verifyBoundHop3TransparentForProgWith at hhop3
  rcases Option.isSome_iff_exists.mp hhop3 with ⟨_, hrun3⟩
  by_cases hg : hop3Params.mode != .transparent || !hop3Params.shapeValid ||
      hop3Params.numCols != 20 || !hop3Cfg.isValid
  · simp [hg] at hrun3
  simp only [hg, Bool.false_eq_true, ↓reduceIte] at hrun3
  rcases Option.bind_eq_some_iff.mp hrun3 with ⟨⟨airSection, whirBody⟩, _, hrun3⟩
  rcases Option.bind_eq_some_iff.mp hrun3 with ⟨outer, _, hrun3⟩
  rcases Option.bind_eq_some_iff.mp hrun3 with ⟨whirRoot0, _, hrun3⟩
  by_cases hreq : whirRoot0 != outer.root0
  · simp [hreq] at hrun3
  simp only [hreq, Bool.false_eq_true, ↓reduceIte] at hrun3
  by_cases hwhir : !(Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle hop3Params outer.zWhir outer.targets whirBody)
  · simp [hwhir] at hrun3
  exact ⟨hvk, whirBody, outer.zWhir, outer.targets, by
    cases hw : Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle hop3Params outer.zWhir outer.targets whirBody <;>
      simp_all [Cryptix.CertiWHIR.verifyTransparentMulti]⟩

/-! ## 6. Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.decodeWhirEnvelopeV2_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms decodeWhirEnvelopeV2_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.verifyBoundHop4EnvelopeForWhirVerWith_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyBoundHop4EnvelopeForWhirVerWith_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4_pub_io_balance_implies_exact_digests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_pub_io_balance_implies_exact_digests

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.microVm_air_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms microVm_air_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.whirVerSubSelector_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whirVerSubSelector_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.ext5DagResiduals_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ext5DagResiduals_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.sDagAuth_row_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sDagAuth_row_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.whirVerAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms whirVerAir_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4_air_implies_verifyBoundHop3Transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_air_implies_verifyBoundHop3Transparent

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4_air_implies_verifyTransparentMulti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_air_implies_verifyTransparentMulti

/-- **Helium QC P0-1 (`AIR_SHIFT_EVALS = 40`) Shift-Decoding Guard:**
`shiftInOfArray` strictly requires `40` elements (`32` byte-state + `8` predecessor selector bits
`sGPrev[0..4], sBInitPrev[0..4]`) and rejects legacy `32`-element arrays fail-closed! -/
theorem p0_1_shiftInOfArray_requires_40 {arr : Array GoldilocksExt5} :
    (arr.size = 32 → shiftInOfArray arr = none) ∧
    (∀ sIn, shiftInOfArray arr = some sIn →
      arr.size = 40 ∧
      (∀ r : Fin 4, sIn.sGPrev r = arr[32 + r.val]!) ∧
      (∀ r : Fin 4, sIn.sBInitPrev r = arr[36 + r.val]!)) := by
  refine ⟨fun h32 => by simp [shiftInOfArray, h32], fun sIn hs => ?_⟩
  unfold shiftInOfArray at hs
  split at hs
  · rename_i h40
    injection hs with hEq; subst hEq
    exact ⟨by simpa using h40, fun _ => rfl, fun _ => rfl⟩
  · cases hs

private theorem array_getElem!_append_left {α : Type} [Inhabited α] (a b : Array α) (i : Nat)
    (hi : i < a.size) : (a ++ b)[i]! = a[i]! := by
  simp [hi, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _), Array.getElem_append_left]

private theorem array_getElem!_append_right {α : Type} [Inhabited α] (a b : Array α) (i : Nat)
    (hi : a.size ≤ i) : (a ++ b)[i]! = b[i - a.size]! := by
  by_cases hlt : i < a.size + b.size
  · have hlt2 : i - a.size < b.size := by omega
    simp [hlt, hlt2, Array.getElem_append_right hi]
  · have hlt2 : ¬(i - a.size < b.size) := by omega
    simp [hlt, hlt2]

private theorem array_getElem!_set!_ne {α : Type} [Inhabited α] (a : Array α) (i j : Nat)
    (v : α) (hne : i ≠ j) : (a.set! i v)[j]! = a[j]! := by
  by_cases hlt : j < a.size
  · simp [Array.set!_eq_setIfInBounds, hlt, Array.getElem_setIfInBounds_ne hlt hne]
  · simp [Array.set!_eq_setIfInBounds, hlt]

private theorem array_12_get10 {α : Type} [Inhabited α]
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    (#[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11])[10]! = x10 := rfl

/-- Leaf `13` of `tableLeaves` emits ONLY `-w[0][13] TAG_XOR(13)` (ZERO `ConstExt5Lut(8)` supply!). -/
theorem tableLeaves_13 (alphaLu betaBus : GoldilocksExt5) (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) :
    (tableLeaves alphaLu betaBus xHi w)[13]! =
      leafOfOne alphaLu
        ⟨(w 0 13).neg, busFingerprint betaBus tagXor
          [(xorLutTriple xHi ⟨13, by decide⟩).1,
           (xorLutTriple xHi ⟨13, by decide⟩).2.1,
           (xorLutTriple xHi ⟨13, by decide⟩).2.2]⟩ := by
  unfold tableLeaves
  generalize domH0LutTuple xHi = dt
  rcases dt with ⟨domId, h6Lo, h6Hi, h7Lo, h7Hi⟩
  rw [array_getElem!_append_left _ _ 13 (by simp [Array.size_ofFn])]
  rw [getElem!_pos _ 13 (by simp [Array.size_ofFn]), Array.getElem_ofFn]
  dsimp only
  generalize xorLutTriple xHi ⟨13, by decide⟩ = xt
  rcases xt with ⟨u, v, wv⟩
  rfl

/-- **Helium QC P0-2 (`WhirVerAir` `TAG_EXT5_BUS` & `OP_CH_DAG_PUSH`) Closure Theorem:**
1. `whirVerTableLeaves` leaf `13` emits **ONLY** `-w[0][13] TAG_XOR(13)` (ZERO `ConstExt5Lut(8)`
   supply on `TAG_EXT5_BUS`, eliminating any collision with `dag_reg::*`!).
2. `fsmChLeaves` leaf `14` (`OP_CH_DAG_PUSH`) emits multiplicity `-(fsmChOh w 11) * (w 3 0)`
   (`p2`, pinned in `PhaseProgLut(2048)`), strictly independent of unconstrained `ch_b[0] = w 0 0`! -/
theorem p0_2_whirVer_no_constExt5Lut_and_dagPush_pinned_to_p2
    (alphaLu betaBus : GoldilocksExt5) (xHi : Array GoldilocksExt5)
    (phaseTable : Array PhaseEntry) (w : MacroRow GoldilocksExt5) :
    (whirVerTableLeaves alphaLu betaBus xHi phaseTable w)[13]! =
      leafOfOne alphaLu
        ⟨(w 0 13).neg, busFingerprint betaBus tagXor
          [(xorLutTriple xHi ⟨13, by decide⟩).1,
           (xorLutTriple xHi ⟨13, by decide⟩).2.1,
           (xorLutTriple xHi ⟨13, by decide⟩).2.2]⟩ ∧
    (fsmChLeaves alphaLu betaBus w)[14]! =
      leafOfOne alphaLu
        ⟨((fsmChOh w ⟨11, by decide⟩).mul (w 3 0)).neg,
         busFingerprint betaBus tagExt5Bus
          [(w 1 18).add (w 1 4), w 2 0, w 2 1, w 2 2, w 2 3, w 2 4]⟩ := by
  constructor
  · unfold whirVerTableLeaves
    generalize xorLutTriple xHi ⟨12, by decide⟩ = xt12
    rcases xt12 with ⟨u12, v12, w12⟩
    generalize phaseProgLutTuple xHi phaseTable = pt
    rcases pt with ⟨pSt, pOp, pP0, pP1, pP2, pNxt⟩
    rw [array_getElem!_set!_ne _ 12 13 _ (by decide)]
    exact tableLeaves_13 alphaLu betaBus xHi w
  · have hHdrSz : ∀ en yn, (fsmHeaderLeaves alphaLu betaBus w en yn).size = 4 := fun _ _ => rfl
    unfold fsmChLeaves
    rw [array_getElem!_append_right _ _ 14 (by rw [hHdrSz]; decide)]
    rw [hHdrSz]
    exact array_12_get10 _ _ _ _ _ _ _ _ _ _ _ _

/-- **Helium QC P1-2 (`VerifyZk.ExtraMaskOpening`) Guard Theorem:**
Acceptance by `Cryptix.CertiWHIR.verifyWhirZkWithWeightWith H p evalPoint targets (some em) proof`
enforces `p.mode = .zk`, `p.zkSaltBytes = 64`, `p.shapeValid = true`, `em.rDots.size = p.numCols`,
and `em.msbWeights.size ≤ 2 ^ p.logNumRows`! -/
theorem p1_2_verifyWhirZkWithWeight_extraMask_guards (H : WhirHashOracle) (p : WhirParams)
    (evalPoint targets : Array GoldilocksExt5) (em : ExtraMaskOpening) (proof : ByteArray)
    (root0 : Digest64) (maskTarget : GoldilocksExt5)
    (h : Cryptix.CertiWHIR.verifyWhirZkWithWeightWith H p evalPoint targets (some em) proof =
      some (root0, maskTarget)) :
    p.mode = .zk ∧ p.zkSaltBytes = 64 ∧ p.shapeValid = true ∧
    evalPoint.size = p.logNumRows ∧ targets.size = p.numCols ∧
    em.rDots.size = p.numCols ∧ em.msbWeights.size ≤ 2 ^ p.logNumRows := by
  unfold Cryptix.CertiWHIR.verifyWhirZkWithWeightWith at h
  by_cases hg : (p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      evalPoint.size != p.logNumRows || targets.size != p.numCols) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at h; cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at h; dsimp only at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨mode, cur0⟩, _, h⟩
    by_cases hm : (mode != .zk) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)] at h; cases h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at h; dsimp only at h
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur1, r0⟩, _, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur2, mt⟩, _, h⟩
      dsimp only at h
      by_cases hem : (em.rDots.size != p.numCols || decide (em.msbWeights.size > 2 ^ p.logNumRows)) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hem)] at h; cases h
      · clear h
        simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq,
          ne_eq, not_or, Decidable.not_not, not_lt] at hg hem
        have hs : p.shapeValid = true := by
          cases hsv : p.shapeValid
          · exact absurd hsv hg.1.1.2
          · rfl
        exact ⟨hg.1.1.1.1, hg.1.1.1.2, hs, hg.1.2, hg.2, hem.1, hem.2⟩

/-! ## 6b. Semantic Refinement of `ExtraMaskOpening`, `evalMsbSparseWeight`, & `buildHop4ZkMaskBatch` (Helium QC P1-5) -/

private theorem range_forIn_eq_list {m : Type → Type} [Monad m] [LawfulMonad m]
    {β : Type} (a b : Nat) (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [a:b] init f = forIn (List.range' a (b - a)) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

private theorem list_forIn_id_yield_eq_foldl {α β : Type} (xs : List α) (init : β)
    (g : α → β → β) :
    (forIn (m := Id) xs init (fun a b => pure (ForInStep.yield (g a b)))).run =
      xs.foldl (fun b a => g a b) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a tl ih => simp [List.foldl_cons]

private theorem option_forIn_range'_yield_eq_foldl {β : Type} (a b : Nat) (init : β)
    (f : Nat → β → β) :
    forIn (m := Option) [a:b] init (fun i acc => pure (ForInStep.yield (f i acc))) =
      some ((List.range' a (b - a)).foldl (fun acc i => f i acc) init) := by
  rw [range_forIn_eq_list]
  induction (List.range' a (b - a)) generalizing init with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.forIn_cons, Option.pure_def, List.foldl_cons]
    exact ih (f x init)

private theorem option_bind_some_do {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

/-- Boolean multilinear equality bit factor `r` (for `true`) or `1 - r` (for `false`) in `Fp5Model`. -/
noncomputable def eqBitModel (r : Fp5Model) (b : Bool) : Fp5Model :=
  if b then r else 1 - r

/-- Exact LSB-first multilinear equality weight `eq(pt, idx) = ∏_{i < pt.size} eqBit(pt[i], idx_i)`
in `Fp5Model`. -/
noncomputable def eqPointBitWeight (pt : Array GoldilocksExt5) (idx : Nat) : Fp5Model :=
  ∏ i : Fin pt.size, eqBitModel (GoldilocksExt5.toModel (pt[i])) (idx.testBit i.val)

private theorem ext5_one_toModel : GoldilocksExt5.toModel GoldilocksExt5.one = 1 :=
  GoldilocksExt5.toModel_one

private theorem ext5_zero_toModel : GoldilocksExt5.toModel GoldilocksExt5.zero = 0 :=
  GoldilocksExt5.toModel_zero

private theorem testBit_add_two_pow {j k i : Nat} (hj : j < 2 ^ k) :
    (j + 2 ^ k).testBit i = if i = k then true else j.testBit i := by
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (j + 2 ^ i) / 2 ^ i = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hj]
    simp [hdiv]
  · simp only [hik, ↓reduceIte]
    by_cases hlt : i < k
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdvd : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (Nat.le_of_lt hlt)
      have hq : 2 ^ k / 2 ^ i = 2 ^ (k - i) := by
        rw [Nat.pow_div (Nat.le_of_lt hlt) (by decide)]
      have hdiv : (j + 2 ^ k) / 2 ^ i = j / 2 ^ i + 2 ^ (k - i) := by
        rw [Nat.add_div_of_dvd_left hdvd, hq]
      have heven : 2 ^ (k - i) % 2 = 0 := by
        have hpos : 1 ≤ k - i := by omega
        have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
          conv_lhs => rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [h2]; omega
      rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
    · have hgt : k + 1 ≤ i := by omega
      have h1 : j + 2 ^ k < 2 ^ i :=
        lt_of_lt_of_le (by rw [Nat.pow_succ]; omega) (Nat.pow_le_pow_right (by decide) hgt)
      have h2 : j < 2 ^ i := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Exact specification of `VerifyZk.ceilLog2`: for any `len ≤ 2 ^ 64`, `len ≤ 2 ^ ceilLog2 len`. -/
theorem ceilLog2_spec (len : Nat) (hlen : len ≤ 2 ^ 64) : len ≤ 2 ^ ceilLog2 len := by
  have hgo : ∀ (fuel bits : Nat), len ≤ 2 ^ (bits + fuel) →
      len ≤ 2 ^ (ceilLog2.go len bits (2 ^ bits) fuel) := by
    intro fuel
    induction fuel with
    | zero =>
      intro bits h; simpa [ceilLog2.go] using h
    | succ fuel ih =>
      intro bits h
      unfold ceilLog2.go
      split_ifs with hge
      · exact hge
      · have h2 : 2 * 2 ^ bits = 2 ^ (bits + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2]
        exact ih (bits + 1) (by rwa [show bits + 1 + fuel = bits + (fuel + 1) by omega])
  unfold ceilLog2
  exact hgo 64 0 (by simpa using hlen)

/-- Exact semantic refinement of `VerifyZk.buildEqTable`:
produces `2 ^ pt.size` entries where entry `idx` refines `eqPointBitWeight pt idx` in `Fp5Model`. -/
theorem buildEqTable_refines (pt : Array GoldilocksExt5) :
    (buildEqTable pt).size = 2 ^ pt.size ∧
    ∀ (idx : Nat) (hidx : idx < (buildEqTable pt).size),
      GoldilocksExt5.toModel ((buildEqTable pt)[idx]'hidx) = eqPointBitWeight pt idx := by
  let innerStep : Array GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 := fun out r =>
    let omr := GoldilocksExt5.one.sub r
    let p := out.toList.foldl (fun (acc : Array GoldilocksExt5 × Array GoldilocksExt5) v =>
      (acc.1.push (v.mul omr), acc.2.push (v.mul r)))
      (Array.mkEmpty out.size, Array.mkEmpty out.size)
    p.1 ++ p.2
  have hInner : ∀ (out : Array GoldilocksExt5) (r : GoldilocksExt5),
      (innerStep out r).size = 2 * out.size ∧
      (∀ (j : Nat) (hj : j < out.size) (hj' : j < (innerStep out r).size),
        GoldilocksExt5.toModel ((innerStep out r)[j]'hj') =
          GoldilocksExt5.toModel (out[j]'hj) * (1 - GoldilocksExt5.toModel r)) ∧
      (∀ (j : Nat) (hj : j < out.size) (hj' : out.size + j < (innerStep out r).size),
        GoldilocksExt5.toModel ((innerStep out r)[out.size + j]'hj') =
          GoldilocksExt5.toModel (out[j]'hj) * GoldilocksExt5.toModel r) := by
    intro out r
    let omr := GoldilocksExt5.one.sub r
    have hfold : ∀ (xs : List GoldilocksExt5) (lo hi : Array GoldilocksExt5),
        let res := xs.foldl (fun (acc : Array GoldilocksExt5 × Array GoldilocksExt5) v =>
          (acc.1.push (v.mul omr), acc.2.push (v.mul r))) (lo, hi)
        res.1 = lo ++ (xs.map fun v => v.mul omr).toArray ∧
        res.2 = hi ++ (xs.map fun v => v.mul r).toArray := by
      intro xs
      induction xs with
      | nil => intro lo hi; simp
      | cons v tl ih =>
        intro lo hi
        dsimp only
        rw [List.foldl_cons]
        have ⟨h1, h2⟩ := ih (lo.push (v.mul omr)) (hi.push (v.mul r))
        refine ⟨?_, ?_⟩
        · rw [h1]; apply Array.toList_inj.mp; simp
        · rw [h2]; apply Array.toList_inj.mp; simp
    have ⟨hlo, hhi⟩ := hfold out.toList (Array.mkEmpty out.size) (Array.mkEmpty out.size)
    have hlo' : (out.toList.foldl (fun (acc : Array GoldilocksExt5 × Array GoldilocksExt5) v =>
        (acc.1.push (v.mul omr), acc.2.push (v.mul r)))
        (Array.mkEmpty out.size, Array.mkEmpty out.size)).1 =
        (out.toList.map fun v => v.mul omr).toArray := by
      simpa using hlo
    have hhi' : (out.toList.foldl (fun (acc : Array GoldilocksExt5 × Array GoldilocksExt5) v =>
        (acc.1.push (v.mul omr), acc.2.push (v.mul r)))
        (Array.mkEmpty out.size, Array.mkEmpty out.size)).2 =
        (out.toList.map fun v => v.mul r).toArray := by
      simpa using hhi
    have hstepEq : innerStep out r =
        (out.toList.map fun v => v.mul omr).toArray ++ (out.toList.map fun v => v.mul r).toArray := by
      dsimp only [innerStep]; rw [hlo', hhi']
    have hsz : (innerStep out r).size = 2 * out.size := by
      rw [hstepEq, Array.size_append]; simp; omega
    refine ⟨hsz, ?_, ?_⟩
    · intro j hj hj'
      have hget : (innerStep out r)[j]'hj' = (out[j]'hj).mul omr := by
        generalize hA : innerStep out r = arr at hj' ⊢
        have hEq : arr = (out.toList.map fun v => v.mul omr).toArray ++
            (out.toList.map fun v => v.mul r).toArray := hA.symm.trans hstepEq
        subst hEq
        have hjlo : j < (out.toList.map fun v => v.mul omr).toArray.size := by simp [hj]
        rw [Array.getElem_append_left hjlo]; simp
      rw [hget]
      change GoldilocksExt5.toModel ((out[j]'hj) * (GoldilocksExt5.one - r)) = _
      rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_sub, ext5_one_toModel]
    · intro j hj hj'
      have hget : (innerStep out r)[out.size + j]'hj' = (out[j]'hj).mul r := by
        generalize hA : innerStep out r = arr at hj' ⊢
        have hEq : arr = (out.toList.map fun v => v.mul omr).toArray ++
            (out.toList.map fun v => v.mul r).toArray := hA.symm.trans hstepEq
        subst hEq
        have hloSz : (out.toList.map fun v => v.mul omr).toArray.size = out.size := by simp
        rw [Array.getElem_append_right (by omega)]; simp [hloSz]
      rw [hget]
      exact GoldilocksExt5.toModel_mul (out[j]'hj) r
  have hrun : buildEqTable pt = pt.toList.foldl innerStep #[GoldilocksExt5.one] := by
    unfold buildEqTable
    have hstep : ∀ (out : Array GoldilocksExt5) (r : GoldilocksExt5),
        (forIn (m := Id) out (Array.mkEmpty out.size, Array.mkEmpty out.size)
          (fun v (s : Array GoldilocksExt5 × Array GoldilocksExt5) =>
            pure (ForInStep.yield (s.1.push (v.mul (GoldilocksExt5.one.sub r)),
              s.2.push (v.mul r))))).run =
        out.toList.foldl (fun (acc : Array GoldilocksExt5 × Array GoldilocksExt5) v =>
          (acc.1.push (v.mul (GoldilocksExt5.one.sub r)), acc.2.push (v.mul r)))
          (Array.mkEmpty out.size, Array.mkEmpty out.size) := by
      intro out r
      rw [← Array.forIn_toList]
      exact list_forIn_id_yield_eq_foldl out.toList
        (Array.mkEmpty out.size, Array.mkEmpty out.size)
        (fun v (acc : Array GoldilocksExt5 × Array GoldilocksExt5) =>
          (acc.1.push (v.mul (GoldilocksExt5.one.sub r)), acc.2.push (v.mul r)))
    change (forIn (m := Id) pt #[GoldilocksExt5.one] (fun r out => do
      let p ← forIn (m := Id) out (Array.mkEmpty out.size, Array.mkEmpty out.size)
        (fun v (s : Array GoldilocksExt5 × Array GoldilocksExt5) =>
          pure (ForInStep.yield (s.1.push (v.mul (GoldilocksExt5.one.sub r)),
            s.2.push (v.mul r))))
      pure (ForInStep.yield (p.1 ++ p.2)))).run = _
    rw [← Array.forIn_toList]
    have heq : ∀ (xs : List GoldilocksExt5) (init : Array GoldilocksExt5),
        (forIn (m := Id) xs init (fun r out => do
          let p ← forIn (m := Id) out (Array.mkEmpty out.size, Array.mkEmpty out.size)
            (fun v (s : Array GoldilocksExt5 × Array GoldilocksExt5) =>
              pure (ForInStep.yield (s.1.push (v.mul (GoldilocksExt5.one.sub r)),
                s.2.push (v.mul r))))
          pure (ForInStep.yield (p.1 ++ p.2)))).run =
        xs.foldl innerStep init := by
      intro xs
      induction xs with
      | nil => intro init; rfl
      | cons r tl ih =>
        intro init
        simp only [List.forIn_cons, List.foldl_cons, Id.run_bind]
        have hp := hstep init r
        change (forIn (m := Id) tl
          ((forIn (m := Id) init (Array.mkEmpty init.size, Array.mkEmpty init.size)
            (fun v (s : Array GoldilocksExt5 × Array GoldilocksExt5) =>
              pure (ForInStep.yield (s.1.push (v.mul (GoldilocksExt5.one.sub r)),
                s.2.push (v.mul r))))).run.1 ++
           (forIn (m := Id) init (Array.mkEmpty init.size, Array.mkEmpty init.size)
            (fun v (s : Array GoldilocksExt5 × Array GoldilocksExt5) =>
              pure (ForInStep.yield (s.1.push (v.mul (GoldilocksExt5.one.sub r)),
                s.2.push (v.mul r))))).run.2) _).run = _
        rw [hp]
        exact ih (innerStep init r)
    exact heq pt.toList #[GoldilocksExt5.one]
  -- Induct on remaining `xs : List GoldilocksExt5` tracking already-processed prefix `pre`
  have hind : ∀ (xs pre : List GoldilocksExt5) (out : Array GoldilocksExt5),
      out.size = 2 ^ pre.length →
      (∀ (idx : Nat) (hidx : idx < out.size),
        GoldilocksExt5.toModel (out[idx]'hidx) =
          ∏ i : Fin pre.length, eqBitModel (GoldilocksExt5.toModel (pre[i])) (idx.testBit i.val)) →
      let res := xs.foldl innerStep out
      res.size = 2 ^ (pre ++ xs).length ∧
      ∀ (idx : Nat) (hidx : idx < res.size),
        GoldilocksExt5.toModel (res[idx]'hidx) =
          ∏ i : Fin (pre ++ xs).length,
            eqBitModel (GoldilocksExt5.toModel ((pre ++ xs)[i])) (idx.testBit i.val) := by
    intro xs
    induction xs with
    | nil =>
      intro pre out hsz hval
      dsimp only
      rw [List.foldl_nil]
      refine ⟨by simpa using hsz, fun idx hidx => ?_⟩
      rw [hval idx hidx]
      exact Fintype.prod_equiv (finCongr (by simp)) _ _ (fun i => by simp)
    | cons r tl ih =>
      intro pre out hsz hval
      dsimp only
      rw [List.foldl_cons]
      have ⟨hsz1, hlo1, hhi1⟩ := hInner out r
      have hsz' : (innerStep out r).size = 2 ^ (pre ++ [r]).length := by
        rw [hsz1, hsz, List.length_append, List.length_singleton, Nat.pow_succ, Nat.mul_comm]
      have hval' : ∀ (idx : Nat) (hidx : idx < (innerStep out r).size),
          GoldilocksExt5.toModel ((innerStep out r)[idx]'hidx) =
            ∏ i : Fin (pre ++ [r]).length,
              eqBitModel (GoldilocksExt5.toModel ((pre ++ [r])[i])) (idx.testBit i.val) := by
        intro idx hidx
        have hlen : (pre ++ [r]).length = pre.length + 1 := by simp
        have hprodSplit :
            (∏ i : Fin (pre ++ [r]).length,
              eqBitModel (GoldilocksExt5.toModel ((pre ++ [r])[i])) (idx.testBit i.val)) =
            (∏ i : Fin pre.length,
              eqBitModel (GoldilocksExt5.toModel (pre[i])) (idx.testBit i.val)) *
            eqBitModel (GoldilocksExt5.toModel r) (idx.testBit pre.length) := by
          let e : Fin (pre.length + 1) ≃ Fin (pre ++ [r]).length := finCongr hlen.symm
          rw [← Fintype.prod_equiv e
            (fun i => eqBitModel (GoldilocksExt5.toModel ((pre ++ [r])[e i])) (idx.testBit (e i).val))
            (fun j => eqBitModel (GoldilocksExt5.toModel ((pre ++ [r])[j])) (idx.testBit j.val))
            (fun _ => rfl)]
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            have hlt : i.val < pre.length := i.isLt
            simp [e, List.getElem_append_left hlt]
          · simp [e, List.getElem_append_right (le_refl pre.length)]
        rw [hprodSplit]
        by_cases hlt : idx < out.size
        · have hlo := hlo1 idx hlt hidx
          rw [hlo, hval idx hlt]
          have hbitF : idx.testBit pre.length = false := Nat.testBit_lt_two_pow (hsz ▸ hlt)
          simp [eqBitModel, hbitF]
        · have hge : out.size ≤ idx := Nat.le_of_not_lt hlt
          set j := idx - out.size
          have hj : j < out.size := by omega
          have hidxEq : out.size + j = idx := by omega
          have hhi := hhi1 j hj (by omega)
          have hgetEq : (innerStep out r)[idx]'hidx = (innerStep out r)[out.size + j]'(by omega) := by
            congr 1; exact hidxEq.symm
          rw [hgetEq, hhi, hval j hj]
          have hidxPow : idx = j + 2 ^ pre.length := by omega
          have hjPow : j < 2 ^ pre.length := by omega
          have hbitT : idx.testBit pre.length = true := by
            rw [hidxPow, testBit_add_two_pow hjPow]; simp
          rw [show eqBitModel (GoldilocksExt5.toModel r) (idx.testBit pre.length) =
              GoldilocksExt5.toModel r by simp [eqBitModel, hbitT]]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          have hne : i.val ≠ pre.length := Nat.ne_of_lt i.isLt
          rw [hidxPow, testBit_add_two_pow hjPow]
          simp only [hne, ↓reduceIte]
      have hres := ih (pre ++ [r]) (innerStep out r) hsz' hval'
      refine ⟨by simpa [List.append_assoc] using hres.1, fun idx hidx => ?_⟩
      rw [hres.2 idx hidx]
      exact Fintype.prod_equiv (finCongr (by simp [List.append_assoc])) _ _
        (fun i => by simp [List.append_assoc])
  rw [hrun]
  have ⟨hsz, hval⟩ := hind pt.toList [] #[GoldilocksExt5.one] (by simp) (fun idx hidx => by
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0; exact ext5_one_toModel)
  simp only [List.nil_append, Array.length_toList] at hsz hval
  refine ⟨hsz, fun idx hidx => ?_⟩
  rw [hval idx hidx]
  unfold eqPointBitWeight
  refine Finset.prod_congr rfl fun i _ => rfl

/-- **Exact Semantic Refinement of `VerifyZk.evalMsbSparseWeight` (Helium QC P1-5):**
Whenever `evalMsbSparseWeight msbWeights fullPoint = some res` (with `fullPoint.size ≤ 65`, covering
all `m ≤ 64` including production `m_4 = 23`), `res.toModel` equals the EXACT MSB-half sparse
multilinear extension `∑_{off < msbWeights.size} msbWeights[off] · eq(fullPoint, 2^m + off)`! -/
theorem evalMsbSparseWeight_eq_msb_mle (msbWeights fullPoint : Array GoldilocksExt5)
    (hfp : fullPoint.size ≤ 65) (res : GoldilocksExt5)
    (h : evalMsbSparseWeight msbWeights fullPoint = some res) :
    0 < fullPoint.size ∧
    msbWeights.size ≤ 2 ^ (fullPoint.size - 1) ∧
    GoldilocksExt5.toModel res =
      ∑ off : Fin msbWeights.size,
        GoldilocksExt5.toModel (msbWeights[off]) *
          eqPointBitWeight fullPoint (2 ^ (fullPoint.size - 1) + off.val) := by
  unfold evalMsbSparseWeight at h
  by_cases h0 : (fullPoint.size == 0) = true
  · simp [h0] at h
  have hpos : 0 < fullPoint.size := by
    have : fullPoint.size ≠ 0 := by simpa using h0
    omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at h
  set m := fullPoint.size - 1
  by_cases hgt : msbWeights.size > 2 ^ m
  · simp [hgt] at h
  have hle : msbWeights.size ≤ 2 ^ m := Nat.le_of_not_lt hgt
  rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at h
  by_cases hemp : msbWeights.isEmpty = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hemp)] at h
    injection h with hr; subst hr
    have hsz0 : msbWeights.size = 0 := by simpa [Array.isEmpty] using hemp
    refine ⟨hpos, hle, ?_⟩
    rw [ext5_zero_toModel]
    symm
    exact Finset.sum_eq_zero fun off _ => absurd off.isLt (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false hemp)] at h
  set sBits := ceilLog2 msbWeights.size
  by_cases hsgt : sBits > m
  · simp [hsgt] at h
  have hsle : sBits ≤ m := Nat.le_of_not_lt hsgt
  rw [ite_eq_right_of_eq_false _ _ (eq_false hsgt)] at h
  -- Unpack both Option `for` loops via `option_forIn_range'_yield_eq_foldl`
  dsimp only at h
  rw [option_forIn_range'_yield_eq_foldl, option_bind_some_do] at h
  rw [option_forIn_range'_yield_eq_foldl, option_bind_some_do] at h
  rw [Nat.sub_zero] at h
  injection h with hr; subst hr
  set eqLo := buildEqTable (fullPoint.extract 0 sBits)
  have hExtSz : (fullPoint.extract 0 sBits).size = sBits := by
    simp [Array.size_extract]; omega
  have ⟨heqLoSz, heqLoVal⟩ := buildEqTable_refines (fullPoint.extract 0 sBits)
  rw [hExtSz] at heqLoSz
  change eqLo.size = 2 ^ sBits at heqLoSz
  have hmsLe2s : msbWeights.size ≤ 2 ^ sBits :=
    ceilLog2_spec msbWeights.size (hle.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  -- 1. Evaluate `hiFactor` fold
  have hHiFold : ∀ (start len : Nat) (init : GoldilocksExt5) (hbd : start + len ≤ m),
      GoldilocksExt5.toModel
        ((List.range' start len).foldl
          (fun acc i => acc.mul (GoldilocksExt5.one.sub fullPoint[i]!)) init) =
      GoldilocksExt5.toModel init *
        ∏ k : Fin len, (1 - GoldilocksExt5.toModel (fullPoint[start + k.val]'(by omega))) := by
    intro start len
    induction len with
    | zero => intro init _; simp
    | succ len ih =>
      intro init hbd
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
      change GoldilocksExt5.toModel (_ * (GoldilocksExt5.one - fullPoint[start + len]!)) = _
      rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_sub, ext5_one_toModel,
          ih init (by omega), getElem!_pos fullPoint (start + len) (by omega),
          Fin.prod_univ_castSucc, mul_assoc]
      rfl
  -- 2. Evaluate `acc` fold
  have hAccFold : ∀ (len : Nat) (hlen : len ≤ msbWeights.size) (init : GoldilocksExt5),
      GoldilocksExt5.toModel
        ((List.range' 0 len).foldl
          (fun acc off => acc.add (msbWeights[off]!.mul eqLo[off]!)) init) =
      GoldilocksExt5.toModel init +
        ∑ off : Fin len,
          GoldilocksExt5.toModel (msbWeights[off.val]'(by omega)) *
            eqPointBitWeight (fullPoint.extract 0 sBits) off.val := by
    intro len
    induction len with
    | zero => intro _ init; simp
    | succ len ih =>
      intro hlen init
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_add]
      change GoldilocksExt5.toModel (_ + msbWeights[len]! * eqLo[len]!) = _
      rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ih (by omega) init,
          getElem!_pos msbWeights len (by omega),
          getElem!_pos eqLo len (by omega),
          heqLoVal len (by change len < eqLo.size; omega),
          Fin.sum_univ_castSucc, add_assoc]
      rfl
  -- 3. Pointwise factorization of `eqPointBitWeight fullPoint (2^m + off)`
  have hBitSplit : ∀ (off : Fin msbWeights.size),
      GoldilocksExt5.toModel (fullPoint[m]'(by omega)) *
        (∏ k : Fin (m - sBits), (1 - GoldilocksExt5.toModel (fullPoint[sBits + k.val]'(by omega)))) *
        eqPointBitWeight (fullPoint.extract 0 sBits) off.val =
      eqPointBitWeight fullPoint (2 ^ m + off.val) := by
    intro off
    have hoff2s : off.val < 2 ^ sBits := lt_of_lt_of_le off.isLt hmsLe2s
    have hoff2m : off.val < 2 ^ m := lt_of_lt_of_le off.isLt hle
    have hadd : 2 ^ m + off.val = off.val + 2 ^ m := Nat.add_comm _ _
    have hfullSz : fullPoint.size = m + 1 := by omega
    unfold eqPointBitWeight
    let e0 : Fin (m + 1) ≃ Fin fullPoint.size := finCongr hfullSz.symm
    rw [← Fintype.prod_equiv e0
      (fun i => eqBitModel (GoldilocksExt5.toModel (fullPoint[e0 i])) ((2 ^ m + off.val).testBit (e0 i).val))
      (fun j => eqBitModel (GoldilocksExt5.toModel (fullPoint[j])) ((2 ^ m + off.val).testBit j.val))
      (fun _ => rfl)]
    rw [Fin.prod_univ_castSucc]
    have hTop : eqBitModel (GoldilocksExt5.toModel (fullPoint[e0 (Fin.last m)]))
        ((2 ^ m + off.val).testBit (e0 (Fin.last m)).val) =
        GoldilocksExt5.toModel (fullPoint[m]'(by omega)) := by
      have hbitM : (2 ^ m + off.val).testBit m = true := by
        rw [hadd, testBit_add_two_pow hoff2m]; simp
      simp [e0, eqBitModel, hbitM]
    rw [hTop]
    -- Split `Fin m` into `Fin sBits` + `Fin (m - sBits)`
    have hmSplit : sBits + (m - sBits) = m := by omega
    let e1 : Fin (sBits + (m - sBits)) ≃ Fin m := finCongr hmSplit
    rw [← Fintype.prod_equiv e1
      (fun i => eqBitModel (GoldilocksExt5.toModel (fullPoint[e0 (e1 i).castSucc]))
        ((2 ^ m + off.val).testBit (e0 (e1 i).castSucc).val))
      (fun j => eqBitModel (GoldilocksExt5.toModel (fullPoint[e0 j.castSucc]))
        ((2 ^ m + off.val).testBit (e0 j.castSucc).val))
      (fun _ => rfl)]
    rw [Fin.prod_univ_add]
    have hLoEq :
        (∏ i : Fin sBits,
          eqBitModel (GoldilocksExt5.toModel (fullPoint[e0 (e1 (Fin.castAdd (m - sBits) i)).castSucc]))
            ((2 ^ m + off.val).testBit (e0 (e1 (Fin.castAdd (m - sBits) i)).castSucc).val)) =
        ∏ i : Fin (fullPoint.extract 0 sBits).size,
          eqBitModel (GoldilocksExt5.toModel ((fullPoint.extract 0 sBits)[i])) (off.val.testBit i.val) := by
      let eLo : Fin sBits ≃ Fin (fullPoint.extract 0 sBits).size := finCongr hExtSz.symm
      rw [← Fintype.prod_equiv eLo
        (fun i => eqBitModel (GoldilocksExt5.toModel ((fullPoint.extract 0 sBits)[eLo i])) (off.val.testBit (eLo i).val))
        (fun j => eqBitModel (GoldilocksExt5.toModel ((fullPoint.extract 0 sBits)[j])) (off.val.testBit j.val))
        (fun _ => rfl)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne : i.val ≠ m := by omega
      have hbit : (2 ^ m + off.val).testBit i.val = off.val.testBit i.val := by
        rw [hadd, testBit_add_two_pow hoff2m]; simp only [hne, ↓reduceIte]
      have hget : (fullPoint.extract 0 sBits)[eLo i] = fullPoint[i.val]'(by omega) := by
        change (fullPoint.extract 0 sBits)[i.val]'(hExtSz.symm ▸ i.isLt) = fullPoint[i.val]'(by omega)
        simp [Array.getElem_extract]
      have hidx1 : (e0 (e1 (Fin.castAdd (m - sBits) i)).castSucc).val = i.val := rfl
      have hidx2 : (eLo i).val = i.val := rfl
      have hget1 : fullPoint[e0 (e1 (Fin.castAdd (m - sBits) i)).castSucc] = fullPoint[i.val]'(by omega) := rfl
      rw [hget1, hget, hidx1, hidx2, hbit]
    have hMidEq :
        (∏ k : Fin (m - sBits),
          eqBitModel (GoldilocksExt5.toModel (fullPoint[e0 (e1 (Fin.natAdd sBits k)).castSucc]))
            ((2 ^ m + off.val).testBit (e0 (e1 (Fin.natAdd sBits k)).castSucc).val)) =
        ∏ k : Fin (m - sBits), (1 - GoldilocksExt5.toModel (fullPoint[sBits + k.val]'(by omega))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      have hne : sBits + k.val ≠ m := by omega
      have hltPow : off.val < 2 ^ (sBits + k.val) :=
        lt_of_lt_of_le hoff2s (Nat.pow_le_pow_right (by decide) (Nat.le_add_right sBits k.val))
      have hbit : (2 ^ m + off.val).testBit (sBits + k.val) = false := by
        rw [hadd, testBit_add_two_pow hoff2m]
        simp only [hne, ↓reduceIte, Nat.testBit_lt_two_pow hltPow]
      have hidx1 : (e0 (e1 (Fin.natAdd sBits k)).castSucc).val = sBits + k.val := rfl
      have hget1 : fullPoint[e0 (e1 (Fin.natAdd sBits k)).castSucc] =
          fullPoint[sBits + k.val]'(by omega) := rfl
      rw [hget1, hidx1, hbit]
      rfl
    rw [hLoEq, hMidEq]
    ring
  refine ⟨hpos, hle, ?_⟩
  change GoldilocksExt5.toModel (_ * _) = _
  rw [GoldilocksExt5.toModel_mul, hHiFold sBits (m - sBits) fullPoint[m]! (by omega),
      hAccFold msbWeights.size le_rfl GoldilocksExt5.zero,
      getElem!_pos fullPoint m (by omega), ext5_zero_toModel, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun off _ => ?_
  rw [← hBitSplit off, show msbWeights[off.val]'off.isLt = msbWeights[off] from rfl]
  ring

/-- **Semantic `ExtraMaskOpening` Binding Theorem for `verifyWhirZkWithWeightWith` (Helium QC P1-5):**
Acceptance by `verifyWhirZkWithWeightWith H p evalPoint targets (some em) proof = some (root0, maskTarget)`
NOT ONLY enforces all 7 header/length guards, but ALSO proves:
1. `em.msbCoord`, `em.rDots`, `em.maskEval` are absorbed into the transcript BEFORE squeezing
   `(zookRho, batchGamma, betaMask)`,
2. The verifier runs to `cFin.finish = true` with `fullPoint.size = p.logNumRows + 1`,
3. `eqEval (evalPoint.push em.msbCoord) fullPoint = some eqBase` AND
   `evalMsbSparseWeight em.msbWeights fullPoint = some sparseW` (whose `Fp5Model` value equals
   the exact MSB-half sparse MLE sum via `evalMsbSparseWeight_eq_msb_mle`),
4. `baseW` combines `eqBase + betaMask * sparseW` with the Round-0 OOD weights,
5. `evalGluedWeight fullPoint glued baseW = some termW`, `mleEval residual tail = some resEval`,
   and the final sumcheck equation **`claimFin = termW.mul resEval`** holds! -/
theorem verifyWhirZkWithWeightWith_binds_extraMask (H : WhirHashOracle) (p : WhirParams)
    (evalPoint targets : Array GoldilocksExt5) (em : ExtraMaskOpening) (proof : ByteArray)
    (root0 : Digest64) (maskTarget : GoldilocksExt5)
    (h : Cryptix.CertiWHIR.verifyWhirZkWithWeightWith H p evalPoint targets (some em) proof =
      some (root0, maskTarget)) :
    p.mode = .zk ∧ p.zkSaltBytes = 64 ∧ p.shapeValid = true ∧
    evalPoint.size = p.logNumRows ∧ targets.size = p.numCols ∧
    em.rDots.size = p.numCols ∧ em.msbWeights.size ≤ 2 ^ p.logNumRows ∧
    ∃ (ch3 ch4 ch5 : V7Challenger) (zookRho batchGamma betaMask combRand : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5))
      (fullPoint tail residual : Array GoldilocksExt5)
      (glued : Array GluedClaim)
      (eqBase sparseW termW resEval claimFin : GoldilocksExt5),
      (let ch0 := initWhirChallengerMultiWith H p evalPoint targets
       let ch1 := ch0.observeDigest64 root0
       let chMt := observeTaggedWith H ch1 .whirSumcheck
         (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
       let chEm0 := observeTaggedWith H chMt .whirSumcheck
         (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
       let chEm1 := observeTaggedWith H chEm0 .whirSumcheck
         (em.rDots.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty)
       let chEm2 := observeTaggedWith H chEm1 .whirSumcheck
         (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
       sampleChallengeExt5With H chEm2 = some (ch3, zookRho) ∧
       sampleChallengeExt5With H ch3 = some (ch4, batchGamma) ∧
       sampleChallengeExt5With H ch4 = some (ch5, betaMask)) ∧
      fullPoint.size = p.logNumRows + 1 ∧
      eqEval (evalPoint.push em.msbCoord) fullPoint = some eqBase ∧
      evalMsbSparseWeight em.msbWeights fullPoint = some sparseW ∧
      (let combPows := powersExt5 combRand (baseOods.size + 1)
       let baseW0 := eqBase.add (betaMask.mul sparseW)
       let baseWFin := (List.range' 0 baseOods.size).foldl
         (fun bw i => bw.add (combPows[1 + i]!.mul (univariateWeightEval baseOods[i]!.1 fullPoint)))
         baseW0
       evalGluedWeight fullPoint glued baseWFin = some termW) ∧
      mleEval residual tail = some resEval ∧
      claimFin = termW.mul resEval := by
  unfold Cryptix.CertiWHIR.verifyWhirZkWithWeightWith at h
  by_cases hg : (p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      evalPoint.size != p.logNumRows || targets.size != p.numCols) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at h; dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨mode, cur0⟩, _, h⟩
  by_cases hm : (mode != .zk) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at h; dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur1, r0⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur2, mt⟩, _, h⟩
  dsimp only at h
  by_cases hem : (em.rDots.size != p.numCols || decide (em.msbWeights.size > 2 ^ p.logNumRows)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hem)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hem)] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨msbC, hmsb, h⟩
  injection hmsb with hmsbEq; subst hmsbEq
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch3, zookRho⟩, hch3, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch4, batchGamma⟩, hch4, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch5, betaMask⟩, hch5, h⟩
  rw [option_forIn_range'_yield_eq_foldl, option_bind_some_do] at h
  rw [option_forIn_range'_yield_eq_foldl, option_bind_some_do] at h
  dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur3, ch6, baseOods⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch7, combRand⟩, _, h⟩
  rw [option_forIn_range'_yield_eq_foldl, option_bind_some_do] at h
  dsimp only at h
  -- Skip straight past the `numRounds` round loop as a single `Option.bind`!
  rcases Option.bind_eq_some_iff.mp h with ⟨stR, _, h⟩
  rcases stR with ⟨claim, cur, t, currentRoot, allFolds, glued, residual⟩
  dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cFin, _tFin, claimFin, tail⟩, _, h⟩
  by_cases hfin : (!cFin.finish) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfin)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hfin)] at h
  by_cases hfpsz : ((allFolds ++ tail).size != (evalPoint.push em.msbCoord).size) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfpsz)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hfpsz)] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨eqBase, heqBase, h⟩
  dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨sparseW, hsparseW, h⟩
  rw [option_forIn_range'_yield_eq_foldl, option_bind_some_do, Nat.sub_zero] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨termW, htermW, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨resEval, hresEval, h⟩
  by_cases hclm : (claimFin != termW.mul resEval) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hclm)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hclm)] at h
  injection h with hpair
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq,
    ne_eq, not_or, Decidable.not_not, not_lt] at hg hem hfpsz hclm
  have hs : p.shapeValid = true := by
    cases hsv : p.shapeValid
    · exact absurd hsv hg.1.1.2
    · rfl
  refine ⟨hg.1.1.1.1, hg.1.1.1.2, hs, hg.1.2, hg.2, hem.1, hem.2,
    ch3, ch4, ch5, zookRho, batchGamma, betaMask, combRand, baseOods, allFolds ++ tail, tail,
    residual, glued, eqBase, sparseW, termW, resEval, claimFin,
    ⟨hch3, hch4, hch5⟩, ?_, heqBase, hsparseW, htermW, hresEval, hclm⟩
  rw [hfpsz, Array.size_push, hg.1.2]

/-- **`betaMask` Schwartz-Zippel Separation (`≤ 1 / p^5 < 2^{-319}`, Helium QC P1-5):**
If the claimed extra-mask functional `extraClaim` disagrees with the true committed MSB-half
evaluation `extraTrue`, then `baseClaim + β * extraClaim = baseTrue + β * extraTrue` holds for at
most `1 / p^5` of challenges `β ∈ Fp5Model`! -/
theorem extraMask_betaMask_schwartz_zippel (baseClaim extraClaim baseTrue extraTrue : Fp5Model)
    (hne : extraClaim ≠ extraTrue) :
    FractionLE (fun β : Fp5Model =>
      baseClaim + β * extraClaim = baseTrue + β * extraTrue)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  let poly : Fp5Model[X] := C (baseClaim - baseTrue) + C (extraClaim - extraTrue) * X
  have hdeg : poly.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_mul_le).trans ?_
    simp
  have hpolyNe : poly ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun p : Fp5Model[X] => p.coeff 1) h0
    simp only [poly, coeff_add, coeff_C, coeff_C_mul, coeff_X, mul_one, zero_add,
      coeff_zero, one_ne_zero, ↓reduceIte] at hc1
    exact hne (sub_eq_zero.mp hc1)
  have hsub : ∀ β : Fp5Model,
      baseClaim + β * extraClaim = baseTrue + β * extraTrue → poly.eval β = 0 := by
    intro β h
    simp only [poly, eval_add, eval_C, eval_mul, eval_X]
    linear_combination h
  have hfb := fractionLE_eval_eq_zero hpolyNe
  refine (hfb.mono_left hsub).mono_right ?_
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model]; push_cast; rfl
  rw [hcard]
  have hdegR : (poly.natDegree : ℝ) ≤ 1 := by exact_mod_cast hdeg
  have hpos : (0 : ℝ) ≤ (Goldilocks.order : ℝ) ^ 5 := by positivity
  gcongr

/-- **`zookRho` Schwartz-Zippel Separation (`≤ 1 / p^5 < 2^{-319}`, Helium QC P1-5):**
Given `batchedRDots + ρ * em.maskEval = batchedWTrue + ρ * gMaskTrue`:
if `em.maskEval ≠ gMaskTrue` (`⟨W, g_ext⟩`), then this equality holds for at most `1 / p^5` of
challenges `ρ ∈ Fp5Model`! -/
theorem extraMask_zookRho_schwartz_zippel (batchedRDots maskEval batchedWTrue gMaskTrue : Fp5Model)
    (hne : maskEval ≠ gMaskTrue) :
    FractionLE (fun ρ : Fp5Model =>
      batchedRDots + ρ * maskEval = batchedWTrue + ρ * gMaskTrue)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) :=
  extraMask_betaMask_schwartz_zippel batchedRDots maskEval batchedWTrue gMaskTrue hne

/-! ### Semantic Refinement of `buildHop4ZkMaskBatch` (`addZookSumWeights`, `addZookEvalWeights`, `addGkrSpillWeights`) -/

/-- Exact `Fp5Model` inner product `∑_{i < ws.size} ws[i].toModel * g i`. -/
noncomputable def maskInner (ws : Array GoldilocksExt5) (g : Nat → Fp5Model) : Fp5Model :=
  ∑ i : Fin ws.size, GoldilocksExt5.toModel (ws[i]) * g i.val

/-- Exact `Fp5Model` evaluation of a degree-`deg` ZOOK sum-of-univariates mask polynomial stored
at `polyOff` in `g`:
`G(pt) = g(polyOff) + ∑_{j < pt.size} ∑_{e < deg} g(polyOff + 1 + deg * j + e) * pt[j]^(e + 1)`. -/
noncomputable def zookMaskEval (g : Nat → Fp5Model) (polyOff deg : Nat) (pt : Array GoldilocksExt5) : Fp5Model :=
  g polyOff +
    ∑ j : Fin pt.size, ∑ e : Fin deg,
      g (polyOff + 1 + deg * j.val + e.val) * (GoldilocksExt5.toModel (pt[j])) ^ (e.val + 1)

/-- Exact closed-form Boolean hypercube sum of a degree-`deg` ZOOK mask polynomial over `numVars`
variables stored at `polyOff` in `g`. -/
noncomputable def zookMaskHypercubeSum (g : Nat → Fp5Model) (polyOff numVars deg : Nat) : Fp5Model :=
  if numVars = 0 then
    g polyOff
  else
    ((2 ^ numVars : Nat) : Fp5Model) * g polyOff +
    ((2 ^ (numVars - 1) : Nat) : Fp5Model) *
      ∑ i : Fin (deg * numVars), g (polyOff + 1 + i.val)

/-- **Exact Hypercube-Sum Equivalence (`zookMaskHypercubeSum_eq_bool_sum`, Helium QC P1-5):**
`zookMaskHypercubeSum g polyOff numVars deg` equals the literal Boolean hypercube sum
`∑ b : Fin numVars → Bool, zookMaskEval g polyOff deg (Array.ofFn fun j => if b j then 1 else 0)`! -/
theorem zookMaskHypercubeSum_eq_bool_sum (g : Nat → Fp5Model) (polyOff numVars deg : Nat) :
    zookMaskHypercubeSum g polyOff numVars deg =
      ∑ b : Fin numVars → Bool,
        zookMaskEval g polyOff deg
          (Array.ofFn fun j : Fin numVars => if b j then GoldilocksExt5.one else GoldilocksExt5.zero) := by
  unfold zookMaskHypercubeSum zookMaskEval
  by_cases h0 : numVars = 0
  · subst h0
    simp
  · simp only [h0, ↓reduceIte]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    -- Swap `∑ b` inside `∑ j ∑ e`
    have hpt : ∀ (b : Fin numVars → Bool) (j : Fin numVars) (e : Fin deg),
        (GoldilocksExt5.toModel
          ((Array.ofFn fun k : Fin numVars => if b k then GoldilocksExt5.one else GoldilocksExt5.zero)[j.val]'(by simp))) ^ (e.val + 1) =
        if b j then (1 : Fp5Model) else 0 := by
      intro b j e
      rw [Array.getElem_ofFn]
      cases b j <;> simp [ext5_zero_toModel, ext5_one_toModel]
    have hsumSwap :
        (∑ b : Fin numVars → Bool,
          ∑ j : Fin (Array.ofFn fun k : Fin numVars =>
            if b k then GoldilocksExt5.one else GoldilocksExt5.zero).size,
          ∑ e : Fin deg,
            g (polyOff + 1 + deg * j.val + e.val) *
              (GoldilocksExt5.toModel ((Array.ofFn fun k : Fin numVars =>
                if b k then GoldilocksExt5.one else GoldilocksExt5.zero)[j])) ^ (e.val + 1)) =
        ∑ j : Fin numVars, ∑ e : Fin deg,
          g (polyOff + 1 + deg * j.val + e.val) *
            ∑ b : Fin numVars → Bool, (if b j then (1 : Fp5Model) else 0) := by
      have hre : ∀ b : Fin numVars → Bool,
          (∑ j : Fin (Array.ofFn fun k : Fin numVars =>
            if b k then GoldilocksExt5.one else GoldilocksExt5.zero).size,
           ∑ e : Fin deg,
            g (polyOff + 1 + deg * j.val + e.val) *
              (GoldilocksExt5.toModel ((Array.ofFn fun k : Fin numVars =>
                if b k then GoldilocksExt5.one else GoldilocksExt5.zero)[j])) ^ (e.val + 1)) =
          ∑ j : Fin numVars, ∑ e : Fin deg,
            g (polyOff + 1 + deg * j.val + e.val) * (if b j then (1 : Fp5Model) else 0) := by
        intro b
        let ef : Fin numVars ≃ Fin (Array.ofFn fun k : Fin numVars =>
            if b k then GoldilocksExt5.one else GoldilocksExt5.zero).size :=
          finCongr (by simp)
        rw [← Fintype.sum_equiv ef
          (fun j => ∑ e : Fin deg, g (polyOff + 1 + deg * (ef j).val + e.val) *
            (GoldilocksExt5.toModel ((Array.ofFn fun k : Fin numVars =>
              if b k then GoldilocksExt5.one else GoldilocksExt5.zero)[ef j])) ^ (e.val + 1))
          _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
        congr 1; exact hpt b j e
      simp_rw [hre]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum]
    -- Count `{b : Fin numVars → Bool | b j = true}` = `2 ^ (numVars - 1)`
    have hhalf : ∀ j : Fin numVars,
        (∑ b : Fin numVars → Bool, (if b j then (1 : Fp5Model) else 0)) =
        ((2 ^ (numVars - 1) : Nat) : Fp5Model) := by
      intro j
      have hcard : (Finset.univ.filter fun b : Fin numVars → Bool => b j = true).card =
          2 ^ (numVars - 1) := by
        have hdisj : Disjoint
            (Finset.univ.filter fun b : Fin numVars → Bool => b j = true)
            (Finset.univ.filter fun b : Fin numVars → Bool => b j = false) := by
          rw [Finset.disjoint_filter]; intro b _ h1 h2; rw [h1] at h2; cases h2
        have hunion :
            (Finset.univ.filter fun b : Fin numVars → Bool => b j = true) ∪
            (Finset.univ.filter fun b : Fin numVars → Bool => b j = false) = Finset.univ := by
          ext b; simp
        have hbij : (Finset.univ.filter fun b : Fin numVars → Bool => b j = true).card =
            (Finset.univ.filter fun b : Fin numVars → Bool => b j = false).card := by
          refine Finset.card_bij (fun b _ => Function.update b j false) ?_ ?_ ?_
          · intro b _; simp
          · intro b1 hb1 b2 hb2 hupd
            have h1 : b1 j = true := (Finset.mem_filter.mp hb1).2
            have h2 : b2 j = true := (Finset.mem_filter.mp hb2).2
            funext k
            by_cases hk : k = j
            · subst hk; exact h1.trans h2.symm
            · have := congrFun hupd k; simpa [Function.update, hk] using this
          · intro b hb
            refine ⟨Function.update b j true, by simp, ?_⟩
            funext k
            by_cases hk : k = j
            · subst hk; simp [(Finset.mem_filter.mp hb).2]
            · simp [Function.update, hk]
        have htot := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, ← hbij, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin] at htot
        have hpow : 2 ^ numVars = 2 * 2 ^ (numVars - 1) := by
          conv_lhs => rw [show numVars = (numVars - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
      rw [← Finset.sum_filter]
      simp [hcard]
    rw [hsumSwap]
    simp_rw [hhalf, ← Finset.sum_mul, mul_comm]
    congr 1
    -- Bijection `Fin numVars × Fin deg ≃ Fin (deg * numVars)` via `(j, e) ↦ deg * j + e`
    rw [← Fintype.sum_prod_type']
    let ePair : Fin numVars × Fin deg ≃ Fin (deg * numVars) :=
      { toFun := fun p => ⟨deg * p.1.val + p.2.val, by
          have h1 := p.1.isLt; have h2 := p.2.isLt
          have hmul : deg * p.1.val + deg ≤ deg * numVars := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left deg h1
          omega⟩
        invFun := fun i =>
          if hdeg : deg = 0 then
            False.elim (Nat.not_lt_zero i.val (by simpa [hdeg] using i.isLt))
          else
            (⟨i.val / deg, Nat.div_lt_of_lt_mul i.isLt⟩,
             ⟨i.val % deg, Nat.mod_lt _ (Nat.pos_of_ne_zero hdeg)⟩)
        left_inv := fun ⟨j, e⟩ => by
          have hdeg : deg ≠ 0 := Nat.ne_of_gt (Nat.pos_of_ne_zero (by intro hz; exact absurd e.isLt (by omega)))
          simp only [hdeg, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff]
          constructor
          · rw [Nat.mul_add_div (Nat.pos_of_ne_zero hdeg), Nat.div_eq_of_lt e.isLt, Nat.add_zero]
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
        right_inv := fun i => by
          have hdeg : deg ≠ 0 := by intro hz; exact Nat.not_lt_zero i.val (by simpa [hz] using i.isLt)
          simp only [hdeg, ↓reduceDIte, Fin.ext_iff]
          exact Nat.div_add_mod i.val deg }
    exact (Fintype.sum_equiv ePair _ (fun i => g (polyOff + 1 + i.val)) (fun p => by
      simp [ePair, Nat.add_assoc])).symm

/-- Core single-slot inner-product update lemma: adding `delta` to `ws[idx]` increases
`maskInner ws g` by `delta.toModel * g idx`. -/
private theorem maskInner_set!_add (ws : Array GoldilocksExt5) (idx : Nat) (delta : GoldilocksExt5)
    (g : Nat → Fp5Model) (hidx : idx < ws.size) :
    (ws.set! idx (ws[idx]!.add delta)).size = ws.size ∧
    maskInner (ws.set! idx (ws[idx]!.add delta)) g =
      maskInner ws g + GoldilocksExt5.toModel delta * g idx := by
  have hsz : (ws.set! idx (ws[idx]!.add delta)).size = ws.size := by
    simp [Array.set!_eq_setIfInBounds]
  refine ⟨hsz, ?_⟩
  unfold maskInner
  let e : Fin ws.size ≃ Fin (ws.set! idx (ws[idx]!.add delta)).size := finCongr hsz.symm
  rw [← Fintype.sum_equiv e
    (fun i => GoldilocksExt5.toModel ((ws.set! idx (ws[idx]!.add delta))[e i]) * g (e i).val)
    (fun j => GoldilocksExt5.toModel ((ws.set! idx (ws[idx]!.add delta))[j]) * g j.val)
    (fun _ => rfl)]
  let k0 : Fin ws.size := ⟨idx, hidx⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
      ← Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin ws.size =>
        GoldilocksExt5.toModel (ws[i]) * g i.val) (Finset.mem_univ k0)]
  have hAt : GoldilocksExt5.toModel ((ws.set! idx (ws[idx]!.add delta))[e k0]) * g (e k0).val =
      GoldilocksExt5.toModel (ws[k0]) * g k0.val + GoldilocksExt5.toModel delta * g idx := by
    have hget : (ws.set! idx (ws[idx]!.add delta))[e k0] = (ws[idx]'hidx).add delta := by
      change (ws.set! idx (ws[idx]!.add delta))[idx]'(hsz.symm ▸ hidx) = (ws[idx]'hidx).add delta
      simp only [Array.set!_eq_setIfInBounds, getElem!_pos ws idx hidx, Array.getElem_setIfInBounds_self]
    rw [hget]
    change GoldilocksExt5.toModel ((ws[idx]'hidx) + delta) * g idx = _
    rw [GoldilocksExt5.toModel_add, add_mul]; rfl
  have hRest :
      (∑ i ∈ Finset.univ.erase k0,
        GoldilocksExt5.toModel ((ws.set! idx (ws[idx]!.add delta))[e i]) * g (e i).val) =
      ∑ i ∈ Finset.univ.erase k0, GoldilocksExt5.toModel (ws[i]) * g i.val := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : idx ≠ i.val := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq.symm)
    have hget : (ws.set! idx (ws[idx]!.add delta))[e i] = ws[i] := by
      change (ws.set! idx (ws[idx]!.add delta))[i.val]'(hsz.symm ▸ i.isLt) = ws[i.val]'i.isLt
      simp only [Array.set!_eq_setIfInBounds]
      exact Array.getElem_setIfInBounds_ne i.isLt hne
    rw [hget]; rfl
  rw [hAt, hRest]; ring

private theorem toModel_dot_add (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (a.add b) = GoldilocksExt5.toModel a + GoldilocksExt5.toModel b :=
  GoldilocksExt5.toModel_add a b

private theorem toModel_dot_sub (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (a.sub b) = GoldilocksExt5.toModel a - GoldilocksExt5.toModel b :=
  GoldilocksExt5.toModel_sub a b

private theorem toModel_dot_mul (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (a.mul b) = GoldilocksExt5.toModel a * GoldilocksExt5.toModel b :=
  GoldilocksExt5.toModel_mul a b

private theorem toModel_dot_neg (a : GoldilocksExt5) :
    GoldilocksExt5.toModel a.neg = -GoldilocksExt5.toModel a :=
  GoldilocksExt5.toModel_neg a

/-- Exact `Fp5Model` inner-product refinement of `addZookSumWeights` (Helium QC P1-5). -/
theorem addZookSumWeights_inner (ws : Array GoldilocksExt5) (polyOff numVars deg : Nat)
    (scale : GoldilocksExt5) (g : Nat → Fp5Model)
    (hbd : polyOff + deg * numVars < ws.size) :
    (addZookSumWeights ws polyOff numVars deg scale).size = ws.size ∧
    maskInner (addZookSumWeights ws polyOff numVars deg scale) g =
      maskInner ws g + GoldilocksExt5.toModel scale * zookMaskHypercubeSum g polyOff numVars deg := by
  unfold addZookSumWeights zookMaskHypercubeSum
  by_cases h0 : numVars = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    exact maskInner_set!_add ws polyOff scale g (by omega)
  · have hbeq : (numVars == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, h0, ↓reduceIte]
    let ws0 := ws.set! polyOff (ws[polyOff]!.add (scale.mul (ext5OfNat (2 ^ numVars))))
    let s1 := scale.mul (ext5OfNat (2 ^ (numVars - 1)))
    have ⟨hsz0, hin0⟩ := maskInner_set!_add ws polyOff (scale.mul (ext5OfNat (2 ^ numVars))) g (by omega)
    have hrun : (Id.run do
        let twoM := ext5OfNat (2 ^ numVars)
        let twoM1 := ext5OfNat (2 ^ (numVars - 1))
        let mut ws1 := ws.set! polyOff (ws[polyOff]!.add (scale.mul twoM))
        let s1' := scale.mul twoM1
        let count := deg * numVars
        for i in [1:count + 1] do
          ws1 := ws1.set! (polyOff + i) (ws1[polyOff + i]!.add s1')
        return ws1) =
        (List.range' 1 (deg * numVars)).foldl
          (fun acc i => acc.set! (polyOff + i) (acc[polyOff + i]!.add s1)) ws0 := by
      change (forIn (m := Id) [1:deg * numVars + 1] ws0
        (fun i acc => pure (ForInStep.yield (acc.set! (polyOff + i) (acc[polyOff + i]!.add s1))))).run = _
      rw [range_forIn_eq_list, show deg * numVars + 1 - 1 = deg * numVars by omega]
      exact list_forIn_id_yield_eq_foldl _ _ _
    rw [hrun]
    have hloop : ∀ (n : Nat) (hn : n ≤ deg * numVars),
        let res := (List.range' 1 n).foldl
          (fun acc i => acc.set! (polyOff + i) (acc[polyOff + i]!.add s1)) ws0
        res.size = ws.size ∧
        maskInner res g = maskInner ws0 g +
          GoldilocksExt5.toModel s1 * ∑ i : Fin n, g (polyOff + 1 + i.val) := by
      intro n
      induction n with
      | zero => intro _; simp [ws0]
      | succ n ih =>
        intro hn
        dsimp only
        rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
        have ⟨hszP, hinP⟩ := ih (by omega)
        set accP := (List.range' 1 n).foldl
          (fun acc i => acc.set! (polyOff + i) (acc[polyOff + i]!.add s1)) ws0
        have ⟨hszN, hinN⟩ := maskInner_set!_add accP (polyOff + (1 + n)) s1 g (by rw [hszP]; omega)
        refine ⟨hszN.trans hszP, ?_⟩
        rw [hinN, hinP, Fin.sum_univ_castSucc, mul_add, add_assoc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_assoc]
    have ⟨hszF, hinF⟩ := hloop (deg * numVars) le_rfl
    refine ⟨hszF, ?_⟩
    rw [hinF, hin0]
    have h2m : GoldilocksExt5.toModel (scale.mul (ext5OfNat (2 ^ numVars))) =
        GoldilocksExt5.toModel scale * ((2 ^ numVars : Nat) : Fp5Model) := by
      change GoldilocksExt5.toModel (scale * ext5OfNat (2 ^ numVars)) = _
      rw [GoldilocksExt5.toModel_mul, toModel_ext5OfNat]
    have h2m1 : GoldilocksExt5.toModel s1 =
        GoldilocksExt5.toModel scale * ((2 ^ (numVars - 1) : Nat) : Fp5Model) := by
      change GoldilocksExt5.toModel (scale * ext5OfNat (2 ^ (numVars - 1))) = _
      rw [GoldilocksExt5.toModel_mul, toModel_ext5OfNat]
    rw [h2m, h2m1]
    ring

/-- Exact `Fp5Model` inner-product refinement of `addZookEvalWeights` (Helium QC P1-5). -/
theorem addZookEvalWeights_inner (ws : Array GoldilocksExt5) (polyOff deg : Nat)
    (pt : Array GoldilocksExt5) (scale : GoldilocksExt5) (g : Nat → Fp5Model)
    (hbd : polyOff + deg * pt.size < ws.size) :
    (addZookEvalWeights ws polyOff deg pt scale).size = ws.size ∧
    maskInner (addZookEvalWeights ws polyOff deg pt scale) g =
      maskInner ws g + GoldilocksExt5.toModel scale * zookMaskEval g polyOff deg pt := by
  let ws0 := ws.set! polyOff (ws[polyOff]!.add scale)
  have ⟨hsz0, hin0⟩ := maskInner_set!_add ws polyOff scale g (by omega)
  let innerFold (j : Nat) (acc : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    ((List.range' 0 deg).foldl (fun (st : Array GoldilocksExt5 × GoldilocksExt5) e =>
      let idx := polyOff + 1 + deg * j + e
      (st.1.set! idx (st.1[idx]!.add (scale.mul st.2)), st.2.mul pt[j]!))
      (acc, pt[j]!)).1
  have hInner : ∀ (j : Nat) (hj : j < pt.size) (acc : Array GoldilocksExt5),
      acc.size = ws.size →
      (innerFold j acc).size = ws.size ∧
      maskInner (innerFold j acc) g =
        maskInner acc g + GoldilocksExt5.toModel scale *
          ∑ e : Fin deg, g (polyOff + 1 + deg * j + e.val) *
            (GoldilocksExt5.toModel (pt[j]'hj)) ^ (e.val + 1) := by
    intro j hj acc haccSz
    have hstep : ∀ (n : Nat) (hn : n ≤ deg),
        let st := (List.range' 0 n).foldl (fun (st : Array GoldilocksExt5 × GoldilocksExt5) e =>
          let idx := polyOff + 1 + deg * j + e
          (st.1.set! idx (st.1[idx]!.add (scale.mul st.2)), st.2.mul pt[j]!)) (acc, pt[j]!)
        st.1.size = ws.size ∧
        GoldilocksExt5.toModel st.2 = (GoldilocksExt5.toModel (pt[j]'hj)) ^ (n + 1) ∧
        maskInner st.1 g = maskInner acc g + GoldilocksExt5.toModel scale *
          ∑ e : Fin n, g (polyOff + 1 + deg * j + e.val) *
            (GoldilocksExt5.toModel (pt[j]'hj)) ^ (e.val + 1) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp [haccSz, getElem!_pos pt j hj]
      | succ n ih =>
        intro hn
        dsimp only
        rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_add]
        have ⟨hszP, hzpP, hinP⟩ := ih (by omega)
        set stP := (List.range' 0 n).foldl (fun (st : Array GoldilocksExt5 × GoldilocksExt5) e =>
          let idx := polyOff + 1 + deg * j + e
          (st.1.set! idx (st.1[idx]!.add (scale.mul st.2)), st.2.mul pt[j]!)) (acc, pt[j]!)
        have hmulLe : deg * j + deg ≤ deg * pt.size := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left deg hj
        have ⟨hszN, hinN⟩ := maskInner_set!_add stP.1 (polyOff + 1 + deg * j + n)
          (scale.mul stP.2) g (by omega)
        refine ⟨hszN.trans hszP, ?_, ?_⟩
        · change GoldilocksExt5.toModel (stP.2 * pt[j]!) = _
          rw [GoldilocksExt5.toModel_mul, hzpP, getElem!_pos pt j hj, pow_succ]
          ring
        · have hsm : GoldilocksExt5.toModel (scale.mul stP.2) =
              GoldilocksExt5.toModel scale * GoldilocksExt5.toModel stP.2 :=
            GoldilocksExt5.toModel_mul scale stP.2
          rw [hinN, hinP, hsm, hzpP, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          ring
    have ⟨hszD, _, hinD⟩ := hstep deg le_rfl
    exact ⟨hszD, hinD⟩
  have hrun : addZookEvalWeights ws polyOff deg pt scale =
      (List.range' 0 pt.size).foldl (fun acc j => innerFold j acc) ws0 := by
    unfold addZookEvalWeights
    have hinRun : ∀ (j : Nat) (acc : Array GoldilocksExt5),
        ((forIn (m := Id) [0:deg] (acc, pt[j]!)
          (fun e st => pure (ForInStep.yield
            (st.1.set! (polyOff + 1 + deg * j + e)
              (st.1[polyOff + 1 + deg * j + e]!.add (scale.mul st.2)),
             st.2.mul pt[j]!)))).run).1 = innerFold j acc := by
      intro j acc
      rw [range_forIn_eq_list, Nat.sub_zero]
      exact congrArg Prod.fst (list_forIn_id_yield_eq_foldl _ _ _)
    change (forIn (m := Id) [0:pt.size] ws0 (fun j acc => do
      let st ← forIn (m := Id) [0:deg] (acc, pt[j]!)
        (fun e st => pure (ForInStep.yield
          (st.1.set! (polyOff + 1 + deg * j + e)
            (st.1[polyOff + 1 + deg * j + e]!.add (scale.mul st.2)),
           st.2.mul pt[j]!)))
      pure (ForInStep.yield st.1))).run = _
    rw [range_forIn_eq_list, Nat.sub_zero]
    have heq : ∀ (js : List Nat) (init : Array GoldilocksExt5),
        (forIn (m := Id) js init (fun j acc => do
          let st ← forIn (m := Id) [0:deg] (acc, pt[j]!)
            (fun e st => pure (ForInStep.yield
              (st.1.set! (polyOff + 1 + deg * j + e)
                (st.1[polyOff + 1 + deg * j + e]!.add (scale.mul st.2)),
               st.2.mul pt[j]!)))
          pure (ForInStep.yield st.1))).run =
        js.foldl (fun acc j => innerFold j acc) init := by
      intro js
      induction js with
      | nil => intro init; rfl
      | cons j tl ih =>
        intro init
        simp only [List.forIn_cons, List.foldl_cons, Id.run_bind]
        change (forIn (m := Id) tl
          (((forIn (m := Id) [0:deg] (init, pt[j]!) _).run).1) _).run = _
        rw [hinRun j init]
        exact ih (innerFold j init)
    exact heq (List.range' 0 pt.size) ws0
  rw [hrun]
  have houter : ∀ (n : Nat) (hn : n ≤ pt.size),
      let res := (List.range' 0 n).foldl (fun acc j => innerFold j acc) ws0
      res.size = ws.size ∧
      maskInner res g = maskInner ws0 g + GoldilocksExt5.toModel scale *
        ∑ j : Fin n, ∑ e : Fin deg,
          g (polyOff + 1 + deg * j.val + e.val) *
            (GoldilocksExt5.toModel (pt[j.val]'(by omega))) ^ (e.val + 1) := by
    intro n
    induction n with
    | zero => intro _; simp [ws0]
    | succ n ih =>
      intro hn
      dsimp only
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_add]
      have ⟨hszP, hinP⟩ := ih (by omega)
      set accP := (List.range' 0 n).foldl (fun acc j => innerFold j acc) ws0
      have ⟨hszN, hinN⟩ := hInner n (by omega) accP hszP
      refine ⟨hszN, ?_⟩
      rw [hinN, hinP, Fin.sum_univ_castSucc, mul_add, add_assoc]
      simp only [Fin.val_castSucc, Fin.val_last]
  have ⟨hszF, hinF⟩ := houter pt.size le_rfl
  refine ⟨hszF, ?_⟩
  rw [hinF, hin0]
  unfold zookMaskEval
  have hsumEq :
      (∑ j : Fin pt.size, ∑ e : Fin deg,
        g (polyOff + 1 + deg * j.val + e.val) *
          (GoldilocksExt5.toModel (pt[j.val]'j.isLt)) ^ (e.val + 1)) =
      ∑ j : Fin pt.size, ∑ e : Fin deg,
        g (polyOff + 1 + deg * j.val + e.val) *
          (GoldilocksExt5.toModel (pt[j])) ^ (e.val + 1) :=
    Finset.sum_congr rfl fun _ _ => rfl
  rw [hsumEq]
  ring

/-- Exact `Fp5Model` spillover value `yCur * (lamNum * R_num(rCur) + lamDen * R_den(rCur))`
for ZK-GKR layer `k` (at `k = 0`, `R_num = pubRat * g 0, R_den = g 0`; at `k > 0`, folded child
randomizers at `layout.childRandOff[k - 1]`). -/
noncomputable def gkrSpillModel (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout) (k : Nat)
    (pubRat : GoldilocksExt5) (rCur : Array GoldilocksExt5)
    (yCur lamNum lamDen : GoldilocksExt5) : Fp5Model :=
  if k = 0 then
    GoldilocksExt5.toModel yCur *
      (GoldilocksExt5.toModel lamNum * GoldilocksExt5.toModel pubRat +
       GoldilocksExt5.toModel lamDen) * g 0
  else
    let prevSpec := layout.layers[k - 1]!
    let off := layout.childRandOff[k - 1]!
    if prevSpec.arity = 1 then
      let b0 := GoldilocksExt5.toModel (rCur[0]!)
      let rNum := (1 - b0) * g off + b0 * g (off + 1)
      let rDen := (1 - b0) * g (off + 2) + b0 * g (off + 3)
      GoldilocksExt5.toModel yCur *
        (GoldilocksExt5.toModel lamNum * rNum + GoldilocksExt5.toModel lamDen * rDen)
    else
      let b0 := GoldilocksExt5.toModel (rCur[0]!)
      let b1 := GoldilocksExt5.toModel (rCur[1]!)
      let w0 := (1 - b0) * (1 - b1)
      let w1 := b0 * (1 - b1)
      let w2 := (1 - b0) * b1
      let w3 := b0 * b1
      let rNum := w0 * g off + w1 * g (off + 1) + w2 * g (off + 2) + w3 * g (off + 3)
      let rDen := w0 * g (off + 4) + w1 * g (off + 5) + w2 * g (off + 6) + w3 * g (off + 7)
      GoldilocksExt5.toModel yCur *
        (GoldilocksExt5.toModel lamNum * rNum + GoldilocksExt5.toModel lamDen * rDen)

/-- Exact `Fp5Model` inner-product refinement of `addGkrSpillWeights` (Helium QC P1-5). -/
theorem addGkrSpillWeights_inner (ws : Array GoldilocksExt5) (layout : Hop4ZkMaskLayout)
    (k : Nat) (pubRat : GoldilocksExt5) (rCur : Array GoldilocksExt5)
    (yCur lamNum lamDen scale : GoldilocksExt5) (g : Nat → Fp5Model)
    (hbd : if k = 0 then 0 < ws.size
           else layout.childRandOff[k - 1]! +
                (if layout.layers[k - 1]!.arity = 1 then 4 else 8) ≤ ws.size) :
    (addGkrSpillWeights ws layout k pubRat rCur yCur lamNum lamDen scale).size = ws.size ∧
    maskInner (addGkrSpillWeights ws layout k pubRat rCur yCur lamNum lamDen scale) g =
      maskInner ws g +
        GoldilocksExt5.toModel scale * gkrSpillModel g layout k pubRat rCur yCur lamNum lamDen := by
  unfold addGkrSpillWeights gkrSpillModel
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte] at hbd ⊢
    have ⟨hsz, hin⟩ := maskInner_set!_add ws 0
      (scale.mul (yCur.mul ((lamNum.mul pubRat).add lamDen))) g hbd
    refine ⟨hsz, ?_⟩
    rw [hin]
    simp only [toModel_dot_mul, toModel_dot_add]
    ring
  · have hbeq : (k == 0) = false := beq_false_of_ne hk0
    simp only [hbeq, Bool.false_eq_true, hk0, ↓reduceIte] at hbd ⊢
    set off := layout.childRandOff[k - 1]!
    by_cases har : layout.layers[k - 1]!.arity = 1
    · simp only [har, beq_self_eq_true, ↓reduceIte] at hbd ⊢
      let sy := scale.mul yCur
      let b0 := rCur[0]!
      let omb0 := GoldilocksExt5.one.sub b0
      let d0 := sy.mul (lamNum.mul omb0)
      let d1 := sy.mul (lamNum.mul b0)
      let d2 := sy.mul (lamDen.mul omb0)
      let d3 := sy.mul (lamDen.mul b0)
      let w0 := ws.set! off (ws[off]!.add d0)
      let w1 := w0.set! (off + 1) (w0[off + 1]!.add d1)
      let w2 := w1.set! (off + 2) (w1[off + 2]!.add d2)
      have ⟨hsz0, hin0⟩ := maskInner_set!_add ws off d0 g (by omega)
      have ⟨hsz1, hin1⟩ := maskInner_set!_add w0 (off + 1) d1 g (by rw [hsz0]; omega)
      have ⟨hsz2, hin2⟩ := maskInner_set!_add w1 (off + 2) d2 g (by rw [hsz1, hsz0]; omega)
      have ⟨hsz3, hin3⟩ := maskInner_set!_add w2 (off + 3) d3 g (by rw [hsz2, hsz1, hsz0]; omega)
      refine ⟨hsz3.trans (hsz2.trans (hsz1.trans hsz0)), ?_⟩
      rw [hin3, hin2, hin1, hin0]
      simp only [d0, d1, d2, d3, sy, b0, omb0, toModel_dot_mul, toModel_dot_sub, ext5_one_toModel]
      ring
    · have hbeqA : (layout.layers[k - 1]!.arity == 1) = false := beq_false_of_ne har
      simp only [har, hbeqA, Bool.false_eq_true, ↓reduceIte] at hbd ⊢
      let sy := scale.mul yCur
      let b0 := rCur[0]!
      let b1 := rCur[1]!
      let omb0 := GoldilocksExt5.one.sub b0
      let omb1 := GoldilocksExt5.one.sub b1
      let q0 := omb0.mul omb1
      let q1 := b0.mul omb1
      let q2 := omb0.mul b1
      let q3 := b0.mul b1
      let d0 := sy.mul (lamNum.mul q0)
      let d1 := sy.mul (lamNum.mul q1)
      let d2 := sy.mul (lamNum.mul q2)
      let d3 := sy.mul (lamNum.mul q3)
      let d4 := sy.mul (lamDen.mul q0)
      let d5 := sy.mul (lamDen.mul q1)
      let d6 := sy.mul (lamDen.mul q2)
      let d7 := sy.mul (lamDen.mul q3)
      let w0 := ws.set! off (ws[off]!.add d0)
      let w1 := w0.set! (off + 1) (w0[off + 1]!.add d1)
      let w2 := w1.set! (off + 2) (w1[off + 2]!.add d2)
      let w3 := w2.set! (off + 3) (w2[off + 3]!.add d3)
      let w4 := w3.set! (off + 4) (w3[off + 4]!.add d4)
      let w5 := w4.set! (off + 5) (w4[off + 5]!.add d5)
      let w6 := w5.set! (off + 6) (w5[off + 6]!.add d6)
      have ⟨hsz0, hin0⟩ := maskInner_set!_add ws off d0 g (by omega)
      have ⟨hsz1, hin1⟩ := maskInner_set!_add w0 (off + 1) d1 g (by rw [hsz0]; omega)
      have ⟨hsz2, hin2⟩ := maskInner_set!_add w1 (off + 2) d2 g (by rw [hsz1, hsz0]; omega)
      have ⟨hsz3, hin3⟩ := maskInner_set!_add w2 (off + 3) d3 g (by rw [hsz2, hsz1, hsz0]; omega)
      have ⟨hsz4, hin4⟩ := maskInner_set!_add w3 (off + 4) d4 g (by rw [hsz3, hsz2, hsz1, hsz0]; omega)
      have ⟨hsz5, hin5⟩ := maskInner_set!_add w4 (off + 5) d5 g (by rw [hsz4, hsz3, hsz2, hsz1, hsz0]; omega)
      have ⟨hsz6, hin6⟩ := maskInner_set!_add w5 (off + 6) d6 g (by rw [hsz5, hsz4, hsz3, hsz2, hsz1, hsz0]; omega)
      have ⟨hsz7, hin7⟩ := maskInner_set!_add w6 (off + 7) d7 g (by rw [hsz6, hsz5, hsz4, hsz3, hsz2, hsz1, hsz0]; omega)
      refine ⟨hsz7.trans (hsz6.trans (hsz5.trans (hsz4.trans (hsz3.trans (hsz2.trans (hsz1.trans hsz0)))))), ?_⟩
      rw [hin7, hin6, hin5, hin4, hin3, hin2, hin1, hin0]
      simp only [d0, d1, d2, d3, d4, d5, d6, d7, q0, q1, q2, q3, sy, b0, b1, omb0, omb1,
        toModel_dot_mul, toModel_dot_sub, ext5_one_toModel]
      ring

/-- Exact `2 * records.size + 4` ZOOK mask-equation discrepancies in `Fp5Model` batched under
powers of `eta` by `buildHop4ZkMaskBatch`:
- For each GKR layer `k`:
  `(∑ G_k - spill_k - offset_k)` and `(G_k(u_l, y_next) - g_eval_k)`,
- For outer degree-5 AIR sumcheck:
  `(∑ g_air - spill_final - offset_air)` and `(g_air(z_air_ext) - mask_eval_air)`,
- For degree-2 shift-batching sumcheck:
  `(∑ g_sh - offset_sh)` and `(g_sh(z_sh_ext) - mask_eval_sh)`. -/
noncomputable def hop4ZkMaskDiscrepancies (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout)
    (pubRat : GoldilocksExt5) (records : Array GkrZkLayerRecord)
    (rLu : Array GoldilocksExt5) (yFinal lamNum lamDen offsetAir : GoldilocksExt5)
    (zAirExt : Array GoldilocksExt5) (maskEvalAir offsetSh : GoldilocksExt5)
    (zShExt : Array GoldilocksExt5) (maskEvalSh : GoldilocksExt5) : List Fp5Model :=
  let gkrList := (List.range records.size).flatMap fun k =>
    let rRec := records[k]!
    let polyOff := layout.gkrPolyOff[k]!
    [ zookMaskHypercubeSum g polyOff (rRec.spec.bitDepth + 1) rRec.spec.deg -
        gkrSpillModel g layout k pubRat rRec.rCur rRec.yCur GoldilocksExt5.one rRec.lam -
        GoldilocksExt5.toModel rRec.offset,
      zookMaskEval g polyOff rRec.spec.deg (rRec.uL.push rRec.yNext) -
        GoldilocksExt5.toModel rRec.gEval ]
  gkrList ++
  [ zookMaskHypercubeSum g layout.airPolyOff (layout.m - 1) 5 -
      gkrSpillModel g layout records.size pubRat rLu yFinal lamNum lamDen -
      GoldilocksExt5.toModel offsetAir,
    zookMaskEval g layout.airPolyOff 5 zAirExt - GoldilocksExt5.toModel maskEvalAir,
    zookMaskHypercubeSum g layout.shPolyOff (layout.m + 1) 2 - GoldilocksExt5.toModel offsetSh,
    zookMaskEval g layout.shPolyOff 2 zShExt - GoldilocksExt5.toModel maskEvalSh ]

/-- Slot-bounds preconditions ensuring every slot written by `buildHop4ZkMaskBatch` fits strictly
inside `layout.totalSlots`. -/
structure Hop4ZkBatchSlotBounds (layout : Hop4ZkMaskLayout) (records : Array GkrZkLayerRecord)
    (zAirExt zShExt : Array GoldilocksExt5) : Prop where
  h0      : 0 < layout.totalSlots
  hGkr    : ∀ k < records.size,
    let rRec := records[k]!
    layout.gkrPolyOff[k]! + rRec.spec.deg * (rRec.spec.bitDepth + 1) < layout.totalSlots ∧
    layout.gkrPolyOff[k]! + rRec.spec.deg * (rRec.uL.size + 1) < layout.totalSlots ∧
    (k > 0 → layout.childRandOff[k - 1]! + (if layout.layers[k - 1]!.arity = 1 then 4 else 8) ≤ layout.totalSlots)
  hSpillF : if records.size = 0 then 0 < layout.totalSlots
            else layout.childRandOff[records.size - 1]! +
                 (if layout.layers[records.size - 1]!.arity = 1 then 4 else 8) ≤ layout.totalSlots
  hAirSum : layout.airPolyOff + 5 * (layout.m - 1) < layout.totalSlots
  hAirEv  : layout.airPolyOff + 5 * zAirExt.size < layout.totalSlots
  hShSum  : layout.shPolyOff + 2 * (layout.m + 1) < layout.totalSlots
  hShEv   : layout.shPolyOff + 2 * zShExt.size < layout.totalSlots

private theorem residualsPoly_eval_append (a b : List Fp5Model) (x : Fp5Model) :
    (residualsPoly (a ++ b)).eval x =
      (residualsPoly a).eval x + x ^ a.length * (residualsPoly b).eval x := by
  induction a with
  | nil => simp [residualsPoly]
  | cons hd tl ih =>
    simp only [List.cons_append, residualsPoly, eval_add, eval_C, eval_mul, eval_X,
      List.length_cons, pow_succ']
    rw [ih]
    ring

/-- **End-to-End Semantic Refinement of `buildHop4ZkMaskBatch` (Helium QC P1-5):**
Under valid layout slot bounds `hb`, `(msbWeights, maskComb) := buildHop4ZkMaskBatch ...` satisfies:
1. `msbWeights.size = layout.totalSlots`, AND
2. `maskInner msbWeights g - maskComb.toModel = (residualsPoly (hop4ZkMaskDiscrepancies ...)).eval eta.toModel`! -/
theorem buildHop4ZkMaskBatch_inner (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout)
    (pubRat : GoldilocksExt5) (records : Array GkrZkLayerRecord)
    (rLu : Array GoldilocksExt5) (yFinal lamNum lamDen offsetAir : GoldilocksExt5)
    (zAirExt : Array GoldilocksExt5) (maskEvalAir offsetSh : GoldilocksExt5)
    (zShExt : Array GoldilocksExt5) (maskEvalSh eta : GoldilocksExt5)
    (hb : Hop4ZkBatchSlotBounds layout records zAirExt zShExt) :
    let res := buildHop4ZkMaskBatch layout pubRat records rLu yFinal lamNum lamDen offsetAir
      zAirExt maskEvalAir offsetSh zShExt maskEvalSh eta
    res.1.size = layout.totalSlots ∧
    maskInner res.1 g - GoldilocksExt5.toModel res.2 =
      (residualsPoly (hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
        lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh)).eval
        (GoldilocksExt5.toModel eta) := by
  let stepK : (Array GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) → Nat →
      (Array GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) := fun st k =>
    let (wSlots, maskComb, etaPow) := st
    let rRec := records[k]!
    let polyOff := layout.gkrPolyOff[k]!
    let w1 := addZookSumWeights wSlots polyOff (rRec.spec.bitDepth + 1) rRec.spec.deg etaPow
    let w2 := addGkrSpillWeights w1 layout k pubRat rRec.rCur rRec.yCur
      GoldilocksExt5.one rRec.lam etaPow.neg
    let m1 := maskComb.add (etaPow.mul rRec.offset)
    let e1 := etaPow.mul eta
    let w3 := addZookEvalWeights w2 polyOff rRec.spec.deg (rRec.uL.push rRec.yNext) e1
    let m2 := m1.add (e1.mul rRec.gEval)
    let e2 := e1.mul eta
    (w3, m2, e2)
  let initSt : Array GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 :=
    (Array.replicate layout.totalSlots GoldilocksExt5.zero, GoldilocksExt5.zero, GoldilocksExt5.one)
  -- Express the GKR `for k in [0:records.size]` loop as a `List.range` foldl
  have hLoopInv : ∀ (n : Nat) (hn : n ≤ records.size),
      let st := (List.range' 0 n).foldl stepK initSt
      let disc := (List.range n).flatMap fun k =>
        let rRec := records[k]!
        let polyOff := layout.gkrPolyOff[k]!
        [ zookMaskHypercubeSum g polyOff (rRec.spec.bitDepth + 1) rRec.spec.deg -
            gkrSpillModel g layout k pubRat rRec.rCur rRec.yCur GoldilocksExt5.one rRec.lam -
            GoldilocksExt5.toModel rRec.offset,
          zookMaskEval g polyOff rRec.spec.deg (rRec.uL.push rRec.yNext) -
            GoldilocksExt5.toModel rRec.gEval ]
      st.1.size = layout.totalSlots ∧
      GoldilocksExt5.toModel st.2.2 = (GoldilocksExt5.toModel eta) ^ (2 * n) ∧
      disc.length = 2 * n ∧
      maskInner st.1 g - GoldilocksExt5.toModel st.2.1 =
        (residualsPoly disc).eval (GoldilocksExt5.toModel eta) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by simp [initSt], by simp [initSt, ext5_one_toModel], rfl, ?_⟩
      simp [initSt, maskInner, residualsPoly, ext5_zero_toModel]
    | succ n ih =>
      intro hn
      dsimp only
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_add]
      have ⟨hszP, hetaP, hlenP, hinP⟩ := ih (by omega)
      set stP := (List.range' 0 n).foldl stepK initSt
      have ⟨h1, h2, h3⟩ := hb.hGkr n (by omega)
      have hspBd : if n = 0 then 0 < (addZookSumWeights stP.1 (layout.gkrPolyOff[n]!)
          (records[n]!.spec.bitDepth + 1) records[n]!.spec.deg stP.2.2).size
        else layout.childRandOff[n - 1]! + (if layout.layers[n - 1]!.arity = 1 then 4 else 8) ≤
          (addZookSumWeights stP.1 (layout.gkrPolyOff[n]!)
            (records[n]!.spec.bitDepth + 1) records[n]!.spec.deg stP.2.2).size := by
        have hszW1 := (addZookSumWeights_inner stP.1 (layout.gkrPolyOff[n]!)
          (records[n]!.spec.bitDepth + 1) records[n]!.spec.deg stP.2.2 g (by omega)).1
        rw [hszW1, hszP]
        by_cases hn0 : n = 0
        · simp [hn0, hb.h0]
        · simp [hn0, h3 (Nat.pos_of_ne_zero hn0)]
      let w1 := addZookSumWeights stP.1 (layout.gkrPolyOff[n]!)
        (records[n]!.spec.bitDepth + 1) records[n]!.spec.deg stP.2.2
      have ⟨hszW1, hinW1⟩ := addZookSumWeights_inner stP.1 (layout.gkrPolyOff[n]!)
        (records[n]!.spec.bitDepth + 1) records[n]!.spec.deg stP.2.2 g (by rw [hszP]; exact h1)
      let w2 := addGkrSpillWeights w1 layout n pubRat
        records[n]!.rCur records[n]!.yCur GoldilocksExt5.one records[n]!.lam stP.2.2.neg
      have ⟨hszW2, hinW2⟩ := addGkrSpillWeights_inner w1 layout n pubRat
        records[n]!.rCur records[n]!.yCur GoldilocksExt5.one records[n]!.lam stP.2.2.neg g hspBd
      have ⟨hszW3, hinW3⟩ := addZookEvalWeights_inner w2 (layout.gkrPolyOff[n]!)
        records[n]!.spec.deg (records[n]!.uL.push records[n]!.yNext) (stP.2.2.mul eta) g
        (by rw [hszW2, hszW1, hszP, Array.size_push]; exact h2)
      refine ⟨hszW3.trans (hszW2.trans (hszW1.trans hszP)), ?_, ?_, ?_⟩
      · dsimp only [stepK]
        change GoldilocksExt5.toModel ((stP.2.2 * eta) * eta) = _
        rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_mul, hetaP,
            show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pow_succ, pow_succ]
      · rw [List.range_succ, List.flatMap_append, List.length_append, hlenP]; simp; omega
      · rw [List.range_succ, List.flatMap_append, residualsPoly_eval_append, hlenP]
        dsimp only [stepK]
        rw [hinW3, hinW2, hinW1]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, residualsPoly,
          eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero,
          toModel_dot_add, toModel_dot_mul, toModel_dot_neg, hetaP]
        linear_combination hinP
  -- Unfold `buildHop4ZkMaskBatch` to `stGkr` followed by AIR & Shift updates
  set stGkr := (List.range' 0 records.size).foldl stepK initSt
  have hBody : buildHop4ZkMaskBatch layout pubRat records rLu yFinal lamNum lamDen offsetAir
      zAirExt maskEvalAir offsetSh zShExt maskEvalSh eta =
      let (wSlots, maskComb, etaPow) := stGkr
      let wA1 := addZookSumWeights wSlots layout.airPolyOff (layout.m - 1) 5 etaPow
      let wA2 := addGkrSpillWeights wA1 layout records.size pubRat rLu yFinal lamNum lamDen etaPow.neg
      let mA1 := maskComb.add (etaPow.mul offsetAir)
      let eA1 := etaPow.mul eta
      let wA3 := addZookEvalWeights wA2 layout.airPolyOff 5 zAirExt eA1
      let mA2 := mA1.add (eA1.mul maskEvalAir)
      let eA2 := eA1.mul eta
      let wS1 := addZookSumWeights wA3 layout.shPolyOff (layout.m + 1) 2 eA2
      let mS1 := mA2.add (eA2.mul offsetSh)
      let eS1 := eA2.mul eta
      let wS2 := addZookEvalWeights wS1 layout.shPolyOff 2 zShExt eS1
      let mS2 := mS1.add (eS1.mul maskEvalSh)
      (wS2, mS2) := by
    unfold buildHop4ZkMaskBatch
    have hLoopEq : (forIn (m := Id) [0:records.size] initSt
        (fun k st => pure (ForInStep.yield (stepK st k)))).run = stGkr := by
      rw [range_forIn_eq_list, Nat.sub_zero]
      exact list_forIn_id_yield_eq_foldl _ _ _
    change (Id.run (do
      let st ← forIn (m := Id) [0:records.size] initSt
        (fun k st => pure (ForInStep.yield (stepK st k)))
      let (wSlots, maskComb, etaPow) := st
      let wA1 := addZookSumWeights wSlots layout.airPolyOff (layout.m - 1) 5 etaPow
      let wA2 := addGkrSpillWeights wA1 layout records.size pubRat rLu yFinal lamNum lamDen etaPow.neg
      let mA1 := maskComb.add (etaPow.mul offsetAir)
      let eA1 := etaPow.mul eta
      let wA3 := addZookEvalWeights wA2 layout.airPolyOff 5 zAirExt eA1
      let mA2 := mA1.add (eA1.mul maskEvalAir)
      let eA2 := eA1.mul eta
      let wS1 := addZookSumWeights wA3 layout.shPolyOff (layout.m + 1) 2 eA2
      let mS1 := mA2.add (eA2.mul offsetSh)
      let eS1 := eA2.mul eta
      let wS2 := addZookEvalWeights wS1 layout.shPolyOff 2 zShExt eS1
      let mS2 := mS1.add (eS1.mul maskEvalSh)
      return (wS2, mS2))) = _
    simp only [Id.run_bind, hLoopEq]; rfl
  have ⟨hszG, hetaG, hlenG, hinG⟩ := hLoopInv records.size le_rfl
  change GoldilocksExt5.toModel stGkr.2.2 = (GoldilocksExt5.toModel eta) ^ (2 * records.size) at hetaG
  change maskInner stGkr.1 g - GoldilocksExt5.toModel stGkr.2.1 = _ at hinG
  let wA1 := addZookSumWeights stGkr.1 layout.airPolyOff (layout.m - 1) 5 stGkr.2.2
  have ⟨hszA1, hinA1⟩ := addZookSumWeights_inner stGkr.1 layout.airPolyOff (layout.m - 1) 5
    stGkr.2.2 g (by rw [hszG]; exact hb.hAirSum)
  have hspFBd : if records.size = 0 then
      0 < wA1.size
    else layout.childRandOff[records.size - 1]! +
      (if layout.layers[records.size - 1]!.arity = 1 then 4 else 8) ≤ wA1.size := by
    rw [hszA1, hszG]; exact hb.hSpillF
  let wA2 := addGkrSpillWeights wA1 layout records.size pubRat rLu yFinal
    lamNum lamDen stGkr.2.2.neg
  have ⟨hszA2, hinA2⟩ := addGkrSpillWeights_inner wA1 layout records.size pubRat rLu yFinal
    lamNum lamDen stGkr.2.2.neg g hspFBd
  let wA3 := addZookEvalWeights wA2 layout.airPolyOff 5 zAirExt (stGkr.2.2.mul eta)
  have ⟨hszA3, hinA3⟩ := addZookEvalWeights_inner wA2 layout.airPolyOff 5 zAirExt
    (stGkr.2.2.mul eta) g (by rw [hszA2, hszA1, hszG]; exact hb.hAirEv)
  let wS1 := addZookSumWeights wA3 layout.shPolyOff (layout.m + 1) 2 ((stGkr.2.2.mul eta).mul eta)
  have ⟨hszS1, hinS1⟩ := addZookSumWeights_inner wA3 layout.shPolyOff (layout.m + 1) 2
    ((stGkr.2.2.mul eta).mul eta) g (by rw [hszA3, hszA2, hszA1, hszG]; exact hb.hShSum)
  have ⟨hszS2, hinS2⟩ := addZookEvalWeights_inner wS1 layout.shPolyOff 2 zShExt
    (((stGkr.2.2.mul eta).mul eta).mul eta) g
    (by rw [hszS1, hszA3, hszA2, hszA1, hszG]; exact hb.hShEv)
  dsimp only
  rw [hBody]
  dsimp only
  refine ⟨hszS2.trans (hszS1.trans (hszA3.trans (hszA2.trans (hszA1.trans hszG)))), ?_⟩
  unfold hop4ZkMaskDiscrepancies
  rw [residualsPoly_eval_append, hlenG, hinS2, hinS1, hinA3, hinA2, hinA1]
  simp only [residualsPoly, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero,
    toModel_dot_add, toModel_dot_mul, toModel_dot_neg, hetaG]
  linear_combination hinG

/-- **`eta`-Batching Schwartz-Zippel Soundness for `buildHop4ZkMaskBatch` (Helium QC P1-5):**
If ANY of the `2 * records.size + 4` ZOOK mask equations (GKR layer `offset_k` / `g_eval_k`,
outer AIR `offset_air` / `mask_eval_air`, or shift-batching `offset_sh` / `mask_eval_sh`) fails
against the committed MSB mask `g`, then the batched functional `⟨msbWeights, g⟩ = maskComb`
holds for at most `(2 * records.size + 4) / p^5` of challenges `eta ∈ Fp5Model`! -/
theorem buildHop4ZkMaskBatch_eta_schwartz_zippel (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout)
    (pubRat : GoldilocksExt5) (records : Array GkrZkLayerRecord)
    (rLu : Array GoldilocksExt5) (yFinal lamNum lamDen offsetAir : GoldilocksExt5)
    (zAirExt : Array GoldilocksExt5) (maskEvalAir offsetSh : GoldilocksExt5)
    (zShExt : Array GoldilocksExt5) (maskEvalSh : GoldilocksExt5)
    (hfail : ∃ d ∈ hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
      lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh, d ≠ 0) :
    FractionLE (fun η : Fp5Model =>
      (residualsPoly (hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
        lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh)).eval η = 0)
      (((2 * records.size + 4 : Nat) : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  have hsz := foldResiduals_schwartz_zippel hfail
  have hlen : (hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
      lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh).length =
      2 * records.size + 4 := by
    unfold hop4ZkMaskDiscrepancies
    rw [List.length_append]
    have h1 : ((List.range records.size).flatMap fun k =>
        let rRec := records[k]!
        let polyOff := layout.gkrPolyOff[k]!
        [ zookMaskHypercubeSum g polyOff (rRec.spec.bitDepth + 1) rRec.spec.deg -
            gkrSpillModel g layout k pubRat rRec.rCur rRec.yCur GoldilocksExt5.one rRec.lam -
            GoldilocksExt5.toModel rRec.offset,
          zookMaskEval g polyOff rRec.spec.deg (rRec.uL.push rRec.yNext) -
            GoldilocksExt5.toModel rRec.gEval ]).length = 2 * records.size := by
      rw [List.length_flatMap]
      simp [List.map_const', List.sum_replicate, Nat.mul_comm]
    rw [h1]; simp
  simpa [hlen] using hsz

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4_bridged_pub_io_balance_implies_exact_digests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_bridged_pub_io_balance_implies_exact_digests

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.evalMsbSparseWeight_eq_msb_mle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evalMsbSparseWeight_eq_msb_mle

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.verifyWhirZkWithWeightWith_binds_extraMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyWhirZkWithWeightWith_binds_extraMask

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.extraMask_betaMask_schwartz_zippel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extraMask_betaMask_schwartz_zippel

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.zookMaskHypercubeSum_eq_bool_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zookMaskHypercubeSum_eq_bool_sum

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.buildHop4ZkMaskBatch_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms buildHop4ZkMaskBatch_inner

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.buildHop4ZkMaskBatch_eta_schwartz_zippel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms buildHop4ZkMaskBatch_eta_schwartz_zippel

/--
info: 'Cryptix.CertiWHIR.hop4V7JM23ZkCert_ok' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.hop4V7JM23ZkCert_ok

/--
info: 'Cryptix.CertiWHIR.hop4Cdhz25M23ZkCert_ok' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.hop4Cdhz25M23ZkCert_ok

/--
info: 'Cryptix.CertiWHIR.hop4V7JM23TransCert_ok' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.hop4V7JM23TransCert_ok

/--
info: 'Cryptix.CertiWHIR.hop4Cdhz25M23TransCert_ok' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.hop4Cdhz25M23TransCert_ok

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4V7JM23ZkLadder_fullQrom259_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms hop4V7JM23ZkLadder_fullQrom259_ok

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4Cdhz25M23ZkLadder_fullQrom259_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms hop4Cdhz25M23ZkLadder_fullQrom259_ok

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4V7JM23TransLadder_fullQrom259_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms hop4V7JM23TransLadder_fullQrom259_ok

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4Cdhz25M23TransLadder_fullQrom259_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms hop4Cdhz25M23TransLadder_fullQrom259_ok

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.p0_1_shiftInOfArray_requires_40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms p0_1_shiftInOfArray_requires_40

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.p0_2_whirVer_no_constExt5Lut_and_dagPush_pinned_to_p2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms p0_2_whirVer_no_constExt5Lut_and_dagPush_pinned_to_p2

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.p1_2_verifyWhirZkWithWeight_extraMask_guards' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms p1_2_verifyWhirZkWithWeight_extraMask_guards

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4_bridge_zk_implies_verifyTransparentMulti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_bridge_zk_implies_verifyTransparentMulti

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.verifyBoundHop4Envelope_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyBoundHop4Envelope_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.prodWhirVerConfigFor_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prodWhirVerConfigFor_valid

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.pinned_section_8_7_digests_match_hex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pinned_section_8_7_digests_match_hex

end Cryptix.CertiWHIR.Exec.Hop4AirSound
