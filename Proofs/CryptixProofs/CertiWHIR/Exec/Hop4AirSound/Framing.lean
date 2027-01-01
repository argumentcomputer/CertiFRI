import Cryptix.CertiWHIR.Hop4Air
import Cryptix.CertiWHIR.Hop3Air
import CryptixProofs.CertiWHIR.Exec.Ext5AirSound
import CryptixProofs.CertiWHIR.Theory.WhirMCA

/-!
# Hop 4 Envelope Framing, `root_0`-First, Option A `m_4 = 23` Certs, & P0/P1 Guards
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound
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

end Cryptix.CertiWHIR.Exec.Hop4AirSound
