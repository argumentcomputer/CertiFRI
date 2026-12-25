import CryptixProofs.CertiFRI.P3.VerifyCompactZkBytes
import CryptixProofs.CertiFRI.P3.VerifyBytesZkPresetForms

/-!
# Hiding compact bytes at any hiding preset

The theorems of `P3/VerifyCompactZkBytes.lean` for keys without fixed traces and for keys
generated from fixed traces, with the sender bound, integer balance, base-field tuples and plain
base-field tables, at every hiding preset `pr : ZkPreset` (`P3/GoldilocksExt3ZkPreset.lean`):
each is the single-proof theorem of `P3/VerifyBytesZkPresetForms.lean` read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZk_transfer`,
`compactZk_keyed_transfer`), with the same hypotheses, experiment and bound.
-/

namespace Cryptix.CertiFRI.P3.VerifyCompactZkBytes

open Cryptix.CertiFRI.P3.CompactZkTransfer

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_preset_sq`
for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_fieldLift_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftZk starkModel sys P.bounds
                (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1
                (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_preset_sq
    hk hs pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ¬ OneShardStatementHoldsFieldLiftZk starkModel sys P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_preset_sq` for
hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_int_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsIntZk starkModel sys P.bounds
                (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1
                (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_preset_sq
    hk hs pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ¬ OneShardStatementHoldsIntZk starkModel sys P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/--
**`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq`
for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_field_base_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftBaseZk starkModel sys P.bounds
                (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1
                (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq
    hk hs pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ¬ OneShardStatementHoldsFieldLiftBaseZk starkModel sys P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq`
for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_int_base_preset_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsIntBaseZk starkModel sys P.bounds
                (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1
                (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq
    hk hs pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ¬ OneShardStatementHoldsIntBaseZk starkModel sys P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/--
**`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_preset_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_plain_field_base_preset_sq {P : Profile} {vkBytes :
    ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
                (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1
                (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_preset_sq
    hk hs pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ¬ OneShardStatementHoldsFieldPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

/--
**`Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_preset_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_plain_int_base_preset_sq {P : Profile} {vkBytes :
    ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : key.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsIntPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
                (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => compactZkSingleOf key.compactShape (output a).1
                (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_preset_sq
    hk hs pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_transfer hk
      (fun a => ¬ OneShardStatementHoldsIntPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/--
**`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq`
for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_field_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output
                  p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/--
**`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_preset_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output
                  p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/--
**`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq`
for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_base_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output
                  p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/--
**`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_preset_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftFixedZk starkModel sys T P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output
                  p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsFieldLiftFixedZk starkModel sys T P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-- **`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_preset_sq`
for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_int_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsIntFixedZk starkModel sys T P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output
                  p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey
        hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsIntFixedZk starkModel sys T P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/--
**`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_field_base_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftFixedBaseZk starkModel sys T P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output
                  p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsFieldLiftFixedBaseZk starkModel sys T P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/--
**`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_int_base_preset_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsIntFixedBaseZk starkModel sys T P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output
                  p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey
        hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsIntFixedBaseZk starkModel sys T P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/--
**`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_preset_sq {P : Profile} {k₀ :
    ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output
                  p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
        Goldilocks.toZMod P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

section

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

/--
**`Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_preset_sq` for hiding compact bytes**: the same hypotheses, experiment and bound, for an
adversary that outputs claims and compact bytes; the event is read through
`Profile.verifyCompactZkBytesOf` and the decoded compact attempt (`compactZkSingleOf`). -/
theorem verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq {P : Profile} {k₀ :
    ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k₀.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsIntPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output
                  p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ :=
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_preset_sq
    hw hrw hml hck hks hT hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey
        hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compactZk_keyed_transfer (VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck)
      (fun a => ¬ OneShardStatementHoldsIntPlainFixedBaseZk starkModel sys T
        Goldilocks.toZMod P.bounds
        a.preamble) (hb A adv Q hadv) output⟩

end

end Cryptix.CertiFRI.P3.VerifyCompactZkBytes
