import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixedField
import CryptixProofs.CertiFRI.Exec.Stark.BaseFieldStatement

/-!
# Pinned byte-level soundness for keys without fixed traces, with base-field traces

The theorems of `P3/VerifyBytesPinnedNoFixed.lean`, `P3/VerifyBytesPinnedNoFixedPlain.lean` and
`P3/VerifyBytesPinnedNoFixedField.lean`, with the same hypotheses and bounds, on the event that an
accepted batch fails the same statement with base-field tuples
(`Exec/Stark/BaseFieldStatement.lean`):
every coordinate of every tuple has Goldilocks coefficients, and in the plain forms the main
traces are tables `row → column → Goldilocks` on which every zero of every circuit vanishes in
`GoldilocksField = ZMod p`.

The bound is that of `verifyBytesPinned_soundness_v6_569_noFixed`, with
`N = pinnedBatchQueries q S`, `SQ = S · shardQ` and `c = S + 11`:
`(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`.
The key `k` is any key whose bytes the adversary receives; it commits to no fixed trace.

## Main results

* `batchStatementHoldsFieldBase_of_not_violates`: outside the joint violation event, for an
  accepted batch, the statement with balance in the field and base-field tuples holds.
* `verifyBytesPinned_soundness_v6_569_noFixed_field_base`,
  `verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base`: balance in the field.
* `verifyBytesPinned_soundness_v6_569_noFixed_base`,
  `verifyBytesPinned_soundness_v6_569_noFixed_plain_base`: balance over the integers.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  Polynomial

/-! ## What acceptance gives -/

/-- `twoAdic_of_verifyBytesPinnedOf_key`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem twoAdic_of_verifyBytesPinnedOf_keyWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} (hdec : decodeKey (encodeKey k) = some k)
    (hks : k.toPinnedSystem = some sys) (hfixed : sys.FixedOk) {G : DomainSep.KeyedInput → Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOfWith qlog G (encodeKey k) claimsBytes messagesBytes proofBytes = true) :
    ∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤
        TwoAdicOps.twoAdicity (F := Goldilocks) := by
  obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf proofBytes = pb := by simp [pinnedBatchOf, hb]
  rw [hbo]
  simp only [Profile.pinnedBatchCheckOfWith, Bool.and_eq_true] at hchk
  exact twoAdic_of_verifyBatchPinnedWith (qlog := qlog) hfixed hchk.2

/-- **An accepted batch for a key has every trace height, with the blowup, within the two-adic
subgroup of Goldilocks.** -/
theorem twoAdic_of_verifyBytesPinnedOf_key {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} (hdec : decodeKey (encodeKey k) = some k)
    (hks : k.toPinnedSystem = some sys) (hfixed : sys.FixedOk) {G : DomainSep.KeyedInput → Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey k) claimsBytes messagesBytes proofBytes = true) :
    ∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤
        TwoAdicOps.twoAdicity (F := Goldilocks) :=
  twoAdic_of_verifyBytesPinnedOf_keyWith (qlog := Stark.quotientLog) (hdec := hdec) (hks := hks)
    (hfixed := hfixed) (hacc := hacc)

/-- **An accepted batch for a key, with the statement checks of the profile on, has claims and
messages that pass `statementOk`.** -/
theorem statementOk_of_verifyBytesPinnedOf_key {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} (hdec : decodeKey (encodeKey k) = some k)
    (hks : k.toPinnedSystem = some sys) (hstmt : P.statementChecks = true)
    {G : DomainSep.KeyedInput → Digest} {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey k) claimsBytes messagesBytes proofBytes = true) :
    Model.statementOk sys (Model.preambleClaims (pinnedBatchOf proofBytes).batch.preamble)
      (pinnedBatchOf proofBytes).batch.preamble.messages = true := by
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, -, -, hb, -, -, hcl, hml, hadmit⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf proofBytes = pb := by simp [pinnedBatchOf, hb]
  rw [hbo]
  have h := Profile.statementAdmitted_spec hadmit hstmt
  rw [← hcl, ← hml, VerifyBytesPinnedKeyed.batchClaims_eq] at h
  exact h

/-! ## The statement outside the violation event -/

/-- **Outside the joint violation event, the statement with balance in the field and base-field
tuples holds**, for a system without preprocessed indices: the tuples of the Johnson balls of the
base-field rows committed in the log have base-field coefficients when `1 < θ * 2 ^ lb` and every
trace height, with the blowup, exists in the field. -/
theorem batchStatementHoldsFieldBase_of_not_violates {B : BatchBounds}
    {sys : System Goldilocks Digest}
    (hnf : sys.preprocessedIndices.all Option.isNone = true) {pb : PinnedBatch}
    (hpre : PreOk sys B.toBounds pb.batch.preamble)
    (hrows : RowBudgetOk sys B.toBounds pb.batch.preamble)
    {s₀ : Digest} {θ : ℝ} (hθ : 1 < θ * 2 ^ sys.fri.logBlowup)
    (htwo : ∀ q ∈ shardPairs pb.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤
        TwoAdicOps.twoAdicity (F := Goldilocks))
    {fslots slots width : ℕ}
    {l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)}
    {f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x}
    (h : ¬ BatchViolatesPinnedJ s₀ starkModel sys θ l f pb) :
    BatchStatementHoldsFieldBase starkModel sys (emptyTrace sys) B pb.batch.preamble := by
  refine Classical.byContradiction fun hnot => h fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
  refine ⟨w, ⟨fun q hq i => ?_, fun q _ hfix => ?_,
    ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩,
    senderBound_of_not_circCFail hpre hrows (fun q hq => (hpairs q hq).2), hbal⟩,
    fun q hq i n => inBall_coeff_mem_base (hpairs q hq).1 hθ (htwo q hq) i n⟩
  · exact natDegree_le_iff_degree_le.mpr
      (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i))
  · rw [preprocessedIndices_getD_eq_none hnf] at hfix
    exact absurd hfix (by simp)

/-! ## Soundness -/

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys without fixed traces, with
lookup balance in the field and base-field tuples**: the hypotheses and the bound of
`verifyBytesPinned_soundness_v6_569_noFixed_field`, on the event that the decoded preamble of an
accepted batch does not satisfy `BatchStatementHoldsFieldBase` for the empty fixed traces: every
coordinate of every tuple of the statement has Goldilocks coefficients.

The bound, with `N = pinnedBatchQueries q S`, `SQ = S · shardQueriesPinnedSponge` and
`c = S + 11`: `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`.

The key condition: none beyond the checks above; the key commits to no fixed trace, and the
adversary receives the bytes of `k` itself. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_field_base {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  obtain ⟨verifyM, hv, hbound⟩ := VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_sq
    (P := P) hdec hks hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  refine (prob_mono_of_outcome fun out l _ hE => ?_).trans
    ((hbound A (adv (encodeKey k)) Q (hadv _) output).trans (le_of_eq (add_assoc _ _ _).symm))
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun l' f hex => hbad ?_⟩
  have htwo := twoAdic_of_verifyBytesPinnedOf_key hdec hks hfixed hacc
  obtain ⟨-, -, key', sys', -, -, pb, hk', hs', hf, -, -, hb, hcov, hchk, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
  rw [hbo] at hex htwo ⊢
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ sys.fri.logBlowup := by
    rw [hf, hbl]; norm_num
  exact batchStatementHoldsFieldBase_of_not_violates hnf (preOk_of_pinnedBatchCheckOf hchk hcov)
    hcov.rows hθ htwo fun hv => hv hex

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys without fixed traces, with
every constraint enforced on every row of base-field tables and lookup balance in the field**,
for a key whose constraints pass `Admissible.constraintsPlainOk`: the hypotheses and the bound of
`verifyBytesPinned_soundness_v6_569_noFixed_plain_field`, on the event that an accepted batch
fails `BatchStatementHoldsFieldPlainBase` for the empty fixed traces. Outside that event there
are, for every pair (shard, active circuit), a table `row → column → Goldilocks` of its main
columns, on every row of which every zero of the circuit vanishes in `ZMod p`, and stage-1 tuples
of Goldilocks coefficients taking the values of the tables on the rows, whose lookup messages are
balanced in `Fp3Model`.

The bound, with `N = pinnedBatchQueries q S`, `SQ = S · shardQueriesPinnedSponge` and
`c = S + 11`: `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`.

The key condition: none beyond the checks above; the key commits to no fixed trace, and the
adversary receives the bytes of `k` itself. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytesPinned_soundness_v6_569_noFixed_field_base hw hck
    hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := fixedTraceOk_emptyTrace_of_key hw hks hnf
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  have htwo := twoAdic_of_verifyBytesPinnedOf_key hdec hks hfixed hacc
  obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
  rw [hbo] at hS htwo ⊢
  exact hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl) hplainC
    hT (heights_of_pinnedBatchCheckOf hchk) fun q hq => by have := htwo q hq; omega

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys without fixed traces, with
base-field tuples**: the hypotheses and the bound of `verifyBytesPinned_soundness_v6_569_noFixed`,
on the event that the decoded preamble of an accepted batch does not satisfy
`BatchStatementHoldsBase` for the empty fixed traces.

The bound, with `N = pinnedBatchQueries q S`, `SQ = S · shardQueriesPinnedSponge` and
`c = S + 11`: `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`.

The key condition: none beyond the checks above; the key commits to no fixed trace, and the
adversary receives the bytes of `k` itself. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_base {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsBase starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytesPinned_soundness_v6_569_noFixed_field_base hw hck
    hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have := fp3Model_charP
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      hS.toInt hkey (statementOk_of_verifyBytesPinnedOf_key hdec hks hstmt hG.2))⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys without fixed traces, with
every constraint enforced on every row of base-field tables**, for a key whose constraints pass
`Admissible.constraintsPlainOk`: the hypotheses and the bound of
`verifyBytesPinned_soundness_v6_569_noFixed_plain`, on the event that an accepted batch fails
`BatchStatementHoldsPlainBase` for the empty fixed traces. Outside that event there are, for
every pair (shard, active circuit), a table `row → column → Goldilocks` of its main columns, on
every row of which every zero of the circuit vanishes in `ZMod p`, and stage-1 tuples of
Goldilocks coefficients taking the values of the tables on the rows, whose lookup messages are
balanced message by message over the integers.

The bound, with `N = pinnedBatchQueries q S`, `SQ = S · shardQueriesPinnedSponge` and
`c = S + 11`: `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`.

The key condition: none beyond the checks above; the key commits to no fixed trace, and the
adversary receives the bytes of `k` itself. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_plain_base {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytesPinned_soundness_v6_569_noFixed_base hw hck hks
    hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := fixedTraceOk_emptyTrace_of_key hw hks hnf
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  have htwo := twoAdic_of_verifyBytesPinnedOf_key hdec hks hfixed hacc
  obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
  rw [hbo] at hS htwo ⊢
  exact hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl) hplainC
    hT (heights_of_pinnedBatchCheckOf hchk) fun q hq => by have := htwo q hq; omega

end Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed
