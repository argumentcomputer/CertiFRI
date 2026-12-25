import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMultiField
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedFixedField

/-!
# Straight-line extraction with balance in the field for the binary pinned verifier

Knowledge soundness of the binary pinned verifier at `v6` (blowup `4`, at least `128` queries,
query proof of work `20`; `θ = 569 / 1024`, `L = 5`) with the witness predicate `FieldWitness`
(lookup balance in the field), without the key check `balanceKeyOk` or the statement checks of
the profile, at the bound of the soundness theorems with balance in the field
(`soundness_pinnedFixedField_v6_569_checked_sq`,
`verifyBytesPinned_soundness_v6_569_keyed_checked_field`).

The field-level theorems instantiate `Exec/Stark/ExtractPinnedField.lean`. The byte-level ones
use the extractor `extractBytes`, the arity-generic deterministic core
`extractedValidBytesFieldM_of_goodValidField_of_chals`
(`P3/VerifyBytesPinnedExtractMultiField.lean`) with the challenge agreement of the binary walk
(`PinnedWalkChals.byteChals_eq_pinnedChalsOf`), and the transcript hybrid with the byte-level
log for the binary family grammar.

## Results

* `knowledge_pinnedFixedField_v6_569_{all_sq,unique_sq,sq}`: field level.
* `extractedValidBytesField_of_goodValidField`: the deterministic core, binary.
* `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique`,
  `verifyBytesPinned_knowledgeField_v6_569_keyed_checked`: byte level.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- `knowledge_pinnedFixedField_v6_569_all_sq`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem knowledge_pinnedFixedField_v6_569_all_sqWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAcceptsWith qlog s₀ starkModel sys T false f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          ¬ GoodValidFieldWith qlog s₀ starkModel sys T (569 / 1024) B false l (attempt out.1))
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact knowledge_pinnedFixedField_all_sqWith (qlog := qlog) s₀ starkModel sys T (569 / 1024) B false
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun d v hs => rbrSound_pcsTensorP_v6_569 (sys.withFixedCommit d) hbl hqn hqpow v hs)
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 5 hC hZ hβ hγ hpin)
    (by positivity) hT hadv hadvS attempt

/-- **Every candidate family is a field witness, at `v6` over `GoldilocksExt3`,
binary arity, for a key generated from the fixed traces `T`**, with lookup
balance in the field, at the bound of `soundness_pinnedFixedField_v6_569_checked_sq`. -/
theorem knowledge_pinnedFixedField_v6_569_all_sq (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T false f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          ¬ GoodValidField s₀ starkModel sys T (569 / 1024) B false l (attempt out.1))
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  knowledge_pinnedFixedField_v6_569_all_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys)
    (T := T) (B := B) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hadm := hadm) (hpinOk := hpinOk)
    (hmainOk := hmainOk) (hT := hT) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit)
    (hquery := hquery) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt) ..

/-- **Knowledge soundness, with unique stage-1 tuples, at `v6` over `GoldilocksExt3`,
binary arity, for a key generated from the fixed traces `T`**, with lookup
balance in the field, at the bound of `soundness_pinnedFixedField_v6_569_checked_sq`. -/
theorem knowledge_pinnedFixedField_v6_569_unique_sq (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T false f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          ¬ ExtractedValidField s₀ starkModel sys T (569 / 1024) B false l (attempt out.1))
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact knowledge_pinnedFixedField_unique_sq s₀ starkModel sys T (569 / 1024) B false
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun d v hs => rbrSound_pcsTensorP_v6_569 (sys.withFixedCommit d) hbl hqn hqpow v hs)
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 5 hC hZ hβ hγ hpin)
    (by positivity) hT hadv hadvS attempt

/-- **Knowledge soundness at `v6` over `GoldilocksExt3`,
binary arity, for a key generated from the fixed traces `T`**, with lookup
balance in the field, at the bound of `soundness_pinnedFixedField_v6_569_checked_sq`. -/
theorem knowledge_pinnedFixedField_v6_569_sq (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T false f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          ¬ FieldWitness starkModel sys T B (attempt out.1).2.batch.preamble
            (extractPinnedFixed s₀ starkModel sys T (569 / 1024) false l (attempt out.1)))
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact knowledge_pinnedFixedField_sq s₀ starkModel sys T (569 / 1024) B false
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun d v hs => rbrSound_pcsTensorP_v6_569 (sys.withFixedCommit d) hbl hqn hqpow v hs)
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 5 hC hZ hβ hγ hpin)
    (by positivity) hT hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteFaithful VerifyBytesPinnedKeyed VerifyBytesPinnedExtract IdealCoords
  TranscriptSim ExtractWords CommitOutputs PinnedWalkChals PinnedWalkFamily ChainCoupling
  VerifyBytesPinnedExtractMulti
open Polynomial

variable {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}

/-- `extractedValidBytesField_of_goodValidField`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem extractedValidBytesField_of_goodValidFieldWith
  {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (hma : P.multiArity = false)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hqn : 0 < sys.fri.numQueries) (s₀ : Digest)
    {θ : ℝ} {lb : Log ByteAns} {st : St 32 (sys.fri.numQueries + 1)}
    {l2 : CLog 32 (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)}
    {d : Digest} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch (pinnedGrammarFam P k₀ sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords 32 (sys.fri.numQueries + 1) 64) L l2) (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : FixedAcceptsWith qlog P k₀ sys T lb (d, pb))
    (f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : pinnedFixedAcceptsWith qlog s₀ starkModel sys T P.multiArity f (d, pb) = true)
    (hgood : GoodValidFieldWith qlog s₀ starkModel sys T θ P.bounds P.multiArity L'' (d, pb)) :
    ExtractedValidBytesField k₀ sys T P.bounds θ lb d pb := by
  have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y h =>
    hf x y (dlookup_of_prefix h hpre)
  have hch : byteChals k₀ sys lb d pb =
      pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb :=
    byteChals_eq_pinnedChalsOfWith (qlog := qlog)
      (T := T) hma hadm hpinOk hmainOk le_rfl s₀ hr hco hb hb' hacc f hfL
  exact extractedValidBytesFieldM_of_goodValidField_of_chalsWith (qlog := qlog) hqn s₀ hr hco hkeys hpre hacc f hf
    hfacc hch hgood

/-- **The deterministic core for the binary family grammar, with balance in the field.** As
`extractedValidBytesFieldM_of_goodValidField`, for the binary pinned verifier. -/
theorem extractedValidBytesField_of_goodValidField (hma : P.multiArity = false)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hqn : 0 < sys.fri.numQueries) (s₀ : Digest)
    {θ : ℝ} {lb : Log ByteAns} {st : St 32 (sys.fri.numQueries + 1)}
    {l2 : CLog 32 (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)}
    {d : Digest} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch (pinnedGrammarFam P k₀ sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords 32 (sys.fri.numQueries + 1) 64) L l2) (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : FixedAccepts P k₀ sys T lb (d, pb))
    (f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : pinnedFixedAccepts s₀ starkModel sys T P.multiArity f (d, pb) = true)
    (hgood : GoodValidField s₀ starkModel sys T θ P.bounds P.multiArity L'' (d, pb)) :
    ExtractedValidBytesField k₀ sys T P.bounds θ lb d pb :=
  extractedValidBytesField_of_goodValidFieldWith (qlog := Stark.quotientLog) (hma := hma)
    (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk) (hqn := hqn) (s₀ := s₀) (hr := hr)
    (hco := hco) (hkeys := hkeys) (hb := hb) (hb' := hb') (hpre := hpre) (hacc := hacc) (f := f)
    (hf := hf) (hfacc := hfacc) (hgood := hgood) ..

/-- `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked_uniqueWith
  {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulWith (qlog := qlog) P k₀ sys T
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedCheckOf_of_verifyBytesPinnedOfWith (qlog := qlog) P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]
    rw [add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) (NT + Q))
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have hqn0 : 0 < sys.fri.numQueries := by omega
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × PinnedBatch := fun p => (p.1, pinnedBatchOf (output p.2).2.2)
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch (pinnedGrammarFam P k₀ sys) s₀ (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes)
    (fun f a => pinnedFixedAcceptsWith qlog s₀ starkModel sys T P.multiArity f a)
    (FixedAcceptsWith qlog P k₀ sys T)
      (fixedSoundWith (qlog := qlog) P k₀ sys T hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
  let E : Log ByteAns → Digest × PinnedBatch → Prop := fun l a =>
    ¬ ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l a.1 a.2
  let attemptL : (Digest × A) × Log ByteAns → Digest × PinnedBatch := fun p => attempt p.1
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
        (((Digest × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) attemptL
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss_log S hv hfaith (keyedAdversary k₀ sys T adv)
    hadvK attempt E cont hcont
  have hQ := S.queryBound_adversaryLog hv.queryBound hadvK attempt
  have hQs := S.queryBoundOn_adversaryLog (P := IsSqueezeQ)
    (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch
      (pinnedGrammarFam P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal := knowledge_pinnedFixedField_v6_569_all_sqWith (qlog := qlog) s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hpinOk hmainOk hT le_rfl le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num) hQ hQs
    attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt) attemptL :=
    bind_batchExperimentPinnedFixed s₀ sys T _ _ attemptL
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -⟩ := fixedCheckOf_of_verifyBytesPinnedOfWith (qlog := qlog) P k₀ sys T hdec hsys
      (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans (hideal.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
    have hfacc' := hfacc
    rw [hma] at hfacc'
    have hcov : BatchCoveredPinned (sys.withFixedCommit (attemptL out.1).1) P.bounds.toBounds
        (attemptL out.1).2 := by
      obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
      have h := hV G0 hG0
      simp only [fixedCheckOfWith, Bool.and_eq_true] at h
      exact batchCoveredPinned_of_pinnedBatchCheckOfWith (qlog := qlog) h.2
    refine ⟨⟨f, hf', hfacc'⟩, hcov, fun hg => hnot ?_⟩
    rw [← hma] at hg
    exact extractedValidBytesField_of_goodValidFieldWith (qlog := qlog) hma hadm hpinOk hmainOk hqn0 s₀ hr hco hkeys
      hb hb' hpre hAcc f hf' hfacc hg
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Knowledge soundness with balance in the field of the binary pinned byte-level verifier for
keys generated from fixed traces, with the stage-1 tuples determined by the byte-level log**, for
binary profiles at `(logBlowup 2, ≥ 128 queries, query proof of work 20)` with at most 64 bits of
commit-phase proof of work, under the hypotheses of
`verifyBytesPinned_soundness_v6_569_keyed_checked_field` (no `balanceKeyOk`, no statement
checks): the probability that `verifyBytesPinnedOf` accepts the generated key with the
adversary's output while the family extracted at `θ = 569 / 1024` from the final byte-level log,
the digest of the key and the proof (`ExtractedValidBytesField`) is not a `FieldWitness` of the
decoded preamble, or its stage-1 tuples are not the only pinned members of their stage-1 balls,
is at most the bound of `verifyBytesPinned_soundness_v6_569_keyed_checked_field`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_knowledgeField_v6_569_keyed_checked_uniqueWith (qlog := Stark.quotientLog)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (s₀ := s₀) ..

/-- **Knowledge soundness with balance in the field of the binary pinned byte-level verifier for
keys generated from fixed traces**: with the hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique`, the probability that
`verifyBytesPinnedOf` accepts the generated key with the adversary's output while the family
extracted from the final byte-level log, the digest of the generated key and the proof bytes
(`extractBytes` at `θ = 569 / 1024`) is not a `FieldWitness` of the decoded preamble is at most
the bound of `verifyBytesPinned_soundness_v6_569_keyed_checked_field`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ FieldWitness starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble
                (extractBytes k₀ sys (569 / 1024) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique hw hck
    hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField
