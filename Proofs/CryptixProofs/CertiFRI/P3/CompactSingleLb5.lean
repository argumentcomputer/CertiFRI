import CryptixProofs.CertiFRI.P3.UnpinnedMultiLb5
import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleImportedField

/-!
# The compact single-proof verifier at `logBlowup = 5` (blowup 32), with balance in the field

Instantiates the variable-arity single-proof ideal and compact byte-level soundness chains
(`P3/GoldilocksExt3SingleMulti.lean`, `P3/VerifyBytesCompactSingleBase.lean`,
`P3/VerifyBytesCompactSingleBaseTight.lean`, `P3/VerifyBytesCompactSingleImportedField.lean`) at
any `Lb5OneShardPreset` (`compact400KBBalancedLb5`, `ultraCompact400KBZkLb5`,
`compact400KBFastLb5`).
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

theorem soundness_singleTensorFixedMultiFieldBase_lb5_checked_sqWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 5 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; exact pr.cap
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri, pr.lb]
  exact (soundness_singleTensorFixedMultiFieldBase_sqWith (qlog := qlog)) s₀ starkModel sys T pr.θ
    hcap B hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1.ge
    hN (Fp3Model.natCast_inj_le hNp) (by omega) pr.θ_pos pr.θ_le_one
    (by rw [hlb]; exact pr.gap) (L := pr.L) (by rw [hlb]; exact pr.list) (by positivity) hfslots
    hslots (by rw [hfri, pr.commitPow]; exact Nat.zero_le _)
    (by rw [hfri]; have := pr.queryPow; omega) hwidth
    (fun d v hs => pr.rbr (sys.withFixedCommit d) hfri hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds pr.L hB hG hC hZ) (by positivity) hT hadv hadvS attempt

theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_lb5_checked_sqWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) (s₀ : D)
    (sys : System Goldilocks D) (B : BatchBounds)
    (hfri : sys.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 5 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; exact pr.cap
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys pr.θ l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri, pr.lb]
  exact (soundness_verifyTensorMultiArityPrunedSpongeJ1_sqWith (qlog := qlog)) s₀ starkModel sys
    hcap pr.θ B.toBounds hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide))
    hshards1.ge hN (Fp3Model.natCast_inj_le hNp) (by omega) pr.θ_pos pr.θ_le_one
    (by rw [hlb]; exact pr.gap) (L := pr.L) (by rw [hlb]; exact pr.list) (by positivity) hfslots
    hslots (by rw [hfri, pr.commitPow]; exact Nat.zero_le _)
    (by rw [hfri]; have := pr.queryPow; omega) hwidth
    (fun v hs => pr.rbr sys hfri hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds pr.L hB hG hC hZ) (by positivity) hadv hadvS attempt

theorem soundness_singleNoFixedFieldBase_lb5_checked_sqWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = pr.fri) (hadm : sys.admissible = true)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 5 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)
      A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; exact pr.cap
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) B
              (attempt out.1).preamble)
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest) := by
  intro hcap
  obtain ⟨-, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri, pr.lb]
  refine (prob_mono ?_ _ _).trans
    ((soundness_verifyTensorMultiArityPrunedSpongeJ1_lb5_checked_sqWith (qlog := qlog)) pr s₀ sys
      B hfri hadm hnum hshards1 htwo hfslots hslots hwidth hadv hadvS attempt)
  rintro out l ⟨f, hf, hacc, hcov, hnot⟩
  exact ⟨f, hf, hacc, hcov, fun hv =>
    hnot (oneShardStatementHoldsFieldBase_of_not_violatesSingle hnf hheightOk
      (by rw [hlb]; exact htwo.trans (by decide)) (θ := pr.θ) (by rw [hlb]; exact pr.agree)
      ((preOk_of_verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog)) s₀ starkModel sys
        B.toBounds hacc hcov hshards1.ge) (fun h => h hv))⟩

end Cryptix.CertiFRI.P3.GoldilocksExt3

namespace Cryptix.CertiFRI.P3.VerifyBytesCompactSingle

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase
  TightBound

theorem verifyCompactSingleBytes_soundness_lb5_keyed_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  (verifyCompactSingleBytes_keyed_good_of_idealWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre)
    (Key.wireOk_spec hw) hck hks hshards1 (pr.multiArity hfri) (by rw [hfri]; exact pr.cap)
    hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_singleTensorFixedMultiFieldBase_lb5_checked_sqWith (qlog := qlog)) pr s₀ sys T
        P.bounds (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf, hfri, pr.lb]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

theorem verifyCompactSingleBytes_soundness_lb5_keyed_plain_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyCompactSingleBytes_soundness_lb5_keyed_field_baseWith (qlog := qlog)) pr hw hck hks hT
      hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOfWith (qlog := qlog))
        hshards1 (pr.multiArity hfri) hdec hsys hT hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

theorem verifyCompactSingleBytes_soundness_lb5_noFixed_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  (verifyCompactSingleBytes_noFixed_good_of_idealWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds pre)
    hw hck hks hshards1 (pr.multiArity hfri) (by rw [hfri]; exact pr.cap)
    (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_singleNoFixedFieldBase_lb5_checked_sqWith (qlog := qlog)) pr s₀ sys P.bounds
        (hf.trans hfri) hadm hnf hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf, hfri, pr.lb]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

theorem verifyCompactSingleBytes_soundness_lb5_noFixed_plain_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyCompactSingleBytes_soundness_lb5_noFixed_field_baseWith (qlog := qlog)) pr hw hck hks
      hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOf_keyWith (qlog := qlog))
        hw hdec hks hnf hshards1 (pr.multiArity hfri) hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

theorem verifyCompactSingleBytes_soundness_lb5_imported_plain_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hsys := toSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨hkd, ?_, fun verifyM adv attempt out l hout hG => ?_, fun G c p =>
    (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p, ?_⟩
  · rw [FixedKeygenEq.run_keygenBytes, hkd]
  · rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot k sys T hout hG, hkd]
  · exact verifyCompactSingleBytes_soundness_lb5_keyed_plain_field_baseWith (qlog := qlog) pr
      (sys := sys.withFixedCommit default) hw hck' (hsys default) hT hshards1 hfri hadm hnum
      hplainC s₀

theorem verifyCompactSingleBytes_soundness_lb5_keyed_field_base_tightWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  (verifyCompactSingleBytes_keyed_good_of_ideal_tightWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre)
    (Key.wireOk_spec hw) hck hks hshards1 (pr.multiArity hfri) (by rw [hfri]; exact pr.cap)
    hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_singleTensorFixedMultiFieldBase_lb5_checked_sqWith (qlog := qlog)) pr s₀ sys T
        P.bounds (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf, hfri, pr.lb]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

theorem verifyCompactSingleBytes_soundness_lb5_keyed_plain_field_base_tightWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyCompactSingleBytes_soundness_lb5_keyed_field_base_tightWith (qlog := qlog)) pr hw hck
      hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOfWith (qlog := qlog))
        hshards1 (pr.multiArity hfri) hdec hsys hT hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_soundness_lb5_noFixed_field_base_tightWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W :=
  (verifyCompactSingleBytes_noFixed_good_of_ideal_tightWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds pre)
    hw hck hks hshards1 (pr.multiArity hfri) (by rw [hfri]; exact pr.cap)
    (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_singleNoFixedFieldBase_lb5_checked_sqWith (qlog := qlog)) pr s₀ sys P.bounds
        (hf.trans hfri) hadm hnf hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf, hfri, pr.lb]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

theorem verifyCompactSingleBytes_soundness_lb5_noFixed_plain_field_base_tightWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyCompactSingleBytes_soundness_lb5_noFixed_field_base_tightWith (qlog := qlog)) pr hw hck
      hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOf_keyWith (qlog := qlog))
        hw hdec hks hnf hshards1 (pr.multiArity hfri) hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_soundness_lb5_imported_plain_field_base_tightWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hsys := toSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨hkd, ?_, fun verifyM adv attempt out l hout hG => ?_, fun G c p =>
    (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p, ?_⟩
  · rw [FixedKeygenEq.run_keygenBytes, hkd]
  · rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot k sys T hout hG, hkd]
  · exact verifyCompactSingleBytes_soundness_lb5_keyed_plain_field_base_tightWith (qlog := qlog) pr
      (sys := sys.withFixedCommit default) hw hck' (hsys default) hT hshards1 hfri hadm hnum
      hplainC s₀

end Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
