import CryptixProofs.CertiFRI.Exec.Stark.PlainBaseZk
import CryptixProofs.CertiFRI.P3.VerifyBytesZkKeyedBase

/-!
# Byte-level soundness of the one-shard hiding verifier with plain zeros and base-field tables

For a key whose zeros are plain (`Admissible.constraintsPlainOk`), the base-field statements of
`P3/VerifyBytesZkBase.lean` and `P3/VerifyBytesZkKeyedBase.lean` give the plain statements of
`Exec/Stark/PlainBaseZk.lean`: the fixed and main traces of every active circuit are tables
`row → column → Goldilocks` on its trace domain, on which every zero of its graph vanishes on
every row in `ZMod p`, the constants read through `Goldilocks.toZMod`, with stage-2 zero and no
challenge; the tuple of the shard takes the values of the tables on the trace domain, satisfies
the constraints at the challenges of the proof, the sender bound and lookup balance (in the field,
or over the integers); for a generated key the fixed columns of the tables are the fixed traces.

Acceptance supplies what the tables need: the preamble is within the bounds and every active
circuit with a fixed trace has its height (`heights_of_batchCheckZkOf`,
`heights_of_singleCheckZkOf`), and the trace heights of a hiding key at `logBlowup = 4` are within
the two-adic subgroup of Goldilocks. Every theorem has the bound and the hypotheses of the theorem
it is derived from, and `Admissible.constraintsPlainOk sys = true`.

## Main results

* Keys without fixed traces: `verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_sq`,
  `verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_sq`,
  `verifyBytesZkSingle_soundness_v6zk_plain_field_base_sq`,
  `verifyBytesZkSingle_soundness_v6zk_plain_int_base_sq`.
* Generated keys: `verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_sq`,
  `verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_sq`,
  `verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_sq`,
  `verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_sq`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- The circuits of `sys.withFixedCommit d` are those of `sys`. -/
theorem withFixedCommit_circuitsZk {F D : Type} [FieldOps F] (sys : System F D) (d : D) :
    (sys.withFixedCommit d).circuits = sys.circuits := rfl

/-- **Every active circuit with a fixed trace of an accepted hiding batch has the height of its
fixed trace**: the shape check of every shard. -/
theorem heights_of_batchCheckZkOf {P : Profile} {G : DomainSep.KeyedInput → Digest} {key : ZkKey}
    {sys : System Goldilocks Digest} {b : ZkBatch} (hma : P.multiArity = true)
    (h : P.batchCheckZkOf G key sys b = true) :
    ∀ hdr ∈ b.preamble.headers, ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight := by
  simp only [Profile.batchCheckZkOf, Profile.verifyBatchZkOf, hma, ↓reduceIte,
    Bool.and_eq_true] at h
  obtain ⟨-, hv⟩ := h
  simp only [Stark.verifyBatchTensorMultiArityZk, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at hv
  obtain ⟨⟨-, hsz⟩, ⟨-, hall⟩, -⟩ := hv
  intro hdr hmem
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hmem
  have hlt : i < b.proofs.size := lt_of_lt_of_eq (Array.getElem?_eq_some_iff.mp hi).1 hsz
  have h := hall ((hdr, b.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hi, Array.getElem?_eq_getElem hlt⟩)
  simp only [Stark.shardOkTensorMultiArityZk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hshape, hactive⟩, -⟩, hlogs⟩, -⟩ := h
  exact heights_of_shapeOkZk hshape hactive hlogs

/-- **Random-oracle soundness of the one-shard hiding byte-level verifier at `ultraCompact400KBZk`,
with every zero enforced on every row and base-field tables, balance in the field.** The
hypotheses and the bound of `verifyBytesZk_oneShard_soundness_v6zk_field_base_sq` and a key whose
zeros are plain (`Admissible.constraintsPlainOk`); the event is that an accepted batch fails
`OneShardStatementHoldsFieldPlainBaseZk` with tables over `ZMod p` (`Goldilocks.toZMod`). -/
theorem verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_sq {P : Profile}
    {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = 4)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_field_base_sq
    hk hs hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC (verifyBytesZkOf_preOk hk hs hma hacc).2.1 htwoK)

/-- **Random-oracle soundness of the one-shard hiding byte-level verifier at `ultraCompact400KBZk`,
with every zero enforced on every row, base-field tables and integer balance.** The hypotheses
and the bound of `verifyBytesZk_oneShard_soundness_v6zk_int_base_sq` and a key whose zeros are
plain; the event is that an accepted batch fails `OneShardStatementHoldsIntPlainBaseZk`. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = 4)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsIntPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_int_base_sq
    hk hs hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC (verifyBytesZkOf_preOk hk hs hma hacc).2.1 htwoK)

end Cryptix.CertiFRI.P3.VerifyBytesZkSound

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- **Every active circuit with a fixed trace of an accepted hiding single proof has the height of
its fixed trace.** -/
theorem heights_of_singleCheckZkOf {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {key : ZkKey} {sys : System Goldilocks Digest} {a : ZkSingleAttempt}
    (hma : P.multiArity = true) (h : P.singleCheckZkOf G key sys a.claims a.proof = true) :
    ∀ hdr ∈ a.preamble.headers, ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight := by
  simp only [Profile.singleCheckZkOf, Profile.verifySingleZkOf, hma, ↓reduceIte,
    Bool.and_eq_true] at h
  obtain ⟨-, hv⟩ := h
  simp only [Stark.verifyTensorMultiArityZk, Bool.and_eq_true] at hv
  have hshape : shapeOkZk key.hidingParams sys a.proof = true := hv.1.1
  intro hdr hmem
  have hdr_eq : hdr = singleHeaderZk a := by
    simpa [SAttemptPrunedZk.preamble, singleHeaderZk] using hmem
  subst hdr_eq
  exact heights_of_shapeOkZk hshape (hdr := singleHeaderZk a) rfl rfl

/-- **Random-oracle soundness of the hiding byte-level single-proof verifier at
`ultraCompact400KBZk`,
with every zero enforced on every row and base-field tables, balance in the field.** The
hypotheses and the bound of `verifyBytesZkSingle_soundness_v6zk_field_base_sq` and a key whose
zeros are plain; the event is that an accepted single proof fails
`OneShardStatementHoldsFieldPlainBaseZk`. -/
theorem verifyBytesZkSingle_soundness_v6zk_plain_field_base_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
                (zkSingleOf (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_field_base_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC (preOk_of_singleCheckZkOf hma (verifyBytesZkSingleOf_singleCheck hk hs hacc).2) htwoK)

/-- **Random-oracle soundness of the hiding byte-level single-proof verifier at
`ultraCompact400KBZk`,
with every zero enforced on every row, base-field tables and integer balance.** The hypotheses
and the bound of `verifyBytesZkSingle_soundness_v6zk_int_base_sq` and a key whose zeros are plain;
the event is that an accepted single proof fails `OneShardStatementHoldsIntPlainBaseZk`. -/
theorem verifyBytesZkSingle_soundness_v6zk_plain_int_base_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsIntPlainBaseZk starkModel sys Goldilocks.toZMod P.bounds
                (zkSingleOf (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_int_base_sq
    hk hs hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC (preOk_of_singleCheckZkOf hma (verifyBytesZkSingleOf_singleCheck hk hs hacc).2) htwoK)

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

namespace Cryptix.CertiFRI.P3.VerifyBytesZkKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk VerifyBytesZkSound ByteLinkPinnedFixed

/-- An accepted batch on the bytes of a key generated from `k₀` has every active circuit with a
fixed trace at the height of its fixed trace, for the template's system. -/
theorem verifyBytesZkOf_keyed_heights {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys) (hma : P.multiArity = true)
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    ∀ hdr ∈ (zkBatchOf proofBytes).preamble.headers, ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight := by
  have hdec := decodeZkKey_zkKeyWith hw hrw hml hck
  have hsys := zkKeyWith_toSystem hks
  obtain ⟨-, b, hb, hchk⟩ := verifyBytesZkOf_batchCheck (hdec d) (hsys d) hacc
  have hbo : zkBatchOf proofBytes = b := by simp [zkBatchOf, hb]
  rw [hbo]
  have hh := heights_of_batchCheckZkOf hma hchk
  rw [withFixedCommit_circuitsZk] at hh
  exact hh

/-- **Random-oracle soundness of the one-shard hiding byte-level verifier at
`ultraCompact400KBZk` for
keys generated from fixed traces, with every zero enforced on every row and base-field tables,
balance in the field.** The hypotheses and the bound of
`verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_sq` and a key whose zeros are plain; the
event is that an accepted batch on the generated key fails
`OneShardStatementHoldsFieldPlainFixedBaseZk` for `T`. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_five_le_of_toSystem hks hlb
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC hT (verifyBytesZkOf_keyed_preOk hw hrw hml hck hks hma hacc).1
    (verifyBytesZkOf_keyed_heights hw hrw hml hck hks hma hacc) htwoK)

/-- **Random-oracle soundness of the one-shard hiding byte-level verifier at
`ultraCompact400KBZk` for
keys generated from fixed traces, with every zero enforced on every row, base-field tables and
integer balance.** The hypotheses and the bound of
`verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_sq` and a key whose zeros are plain; the
event is that an accepted batch on the generated key fails
`OneShardStatementHoldsIntPlainFixedBaseZk`
for `T`. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsIntPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_five_le_of_toSystem hks hlb
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ
    hkey hstmt s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC hT (verifyBytesZkOf_keyed_preOk hw hrw hml hck hks hma hacc).1
    (verifyBytesZkOf_keyed_heights hw hrw hml hck hks hma hacc) htwoK)

end Cryptix.CertiFRI.P3.VerifyBytesZkKeyed

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed

/-- An accepted single proof on the bytes of a key generated from `k₀` has every active circuit
with a fixed trace at the height of its fixed trace, for the template's system. -/
theorem verifyBytesZkSingleOf_keyed_heights {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys) (hma : P.multiArity = true)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {claimsBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ d)) claimsBytes
      proofBytes = true) :
    ∀ hdr ∈ (zkSingleOf claimsBytes proofBytes).preamble.headers,
      ∀ q ∈ (activeIndices hdr.active).zipIdx,
        (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
          2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight := by
  have hdec := decodeZkKey_zkKeyWith hw hrw hml hck
  have hsys := zkKeyWith_toSystem hks
  obtain ⟨-, hchk⟩ := verifyBytesZkSingleOf_singleCheck (hdec d) (hsys d) hacc
  have hh := heights_of_singleCheckZkOf hma hchk
  rw [VerifyBytesZkSound.withFixedCommit_circuitsZk] at hh
  exact hh

/-- **Random-oracle soundness of the hiding byte-level single-proof verifier at
`ultraCompact400KBZk`,
for keys generated from fixed traces, with every zero enforced on every row and base-field tables,
balance in the field.** The hypotheses and the bound of
`verifyBytesZkSingle_soundness_v6zk_keyed_field_base_sq` and a key whose zeros are plain; the event
is that an accepted single proof on the generated key fails
`OneShardStatementHoldsFieldPlainFixedBaseZk` for `T`: Goldilocks tables of the fixed and main
traces on which every zero vanishes on every row. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_five_le_of_toSystem hks hlb
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_field_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC hT (verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hacc).1
    (verifyBytesZkSingleOf_keyed_heights hw hrw hml hck hks hma hacc) htwoK)

/-- **Random-oracle soundness of the hiding byte-level single-proof verifier at
`ultraCompact400KBZk`,
for keys generated from fixed traces, with every zero enforced on every row, base-field tables and
integer balance.** The hypotheses and the bound of
`verifyBytesZkSingle_soundness_v6zk_keyed_int_base_sq` and a key whose zeros are plain; the event
is that an accepted single proof on the generated key fails
`OneShardStatementHoldsIntPlainFixedBaseZk` for `T`. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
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
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsIntPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwoK : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    have := ZkKey.maxLogDegree_add_five_le_of_toSystem hks hlb
    show _ ≤ 32
    omega
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_int_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hS => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    hplainC hT (verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hacc).1
    (verifyBytesZkSingleOf_keyed_heights hw hrw hml hck hks hma hacc) htwoK)

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed
