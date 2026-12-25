import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixedPlain
import CryptixProofs.CertiFRI.Exec.Stark.StatementField

/-!
# Pinned byte-level soundness for keys without fixed traces, with balance in the field

The theorems of `P3/VerifyBytesPinnedNoFixed.lean` and `P3/VerifyBytesPinnedNoFixedPlain.lean`
cover the pinned keys with no fixed trace, and conclude with the statement of a batch with lookup
balance over the integers, which needs the key check `balanceKeyOk` and the statement checks of
the profile (`P.statementChecks`). The theorems of this file have the same bounds without either
check, on the event that an accepted batch fails the statement with lookup balance in the field
(`Exec/Stark/StatementField.lean`) for the empty fixed traces.

## Main results

* `batchStatementHoldsField_of_not_violates`: outside the joint violation event of the pinned
  batch verifier, a preamble within the bounds and the row budgets satisfies
  `BatchStatementHoldsField` for `emptyTrace sys`, when the system has no preprocessed index.
* `verifyBytesPinned_soundness_v6_569_noFixed_field`: the probability that
  `Profile.verifyBytesPinnedOf` accepts the key's bytes with the adversary's output, against an
  oracle agreeing with the final log, while the decoded preamble does not satisfy
  `BatchStatementHoldsField starkModel sys (emptyTrace sys) P.bounds`, is at most
  `(5 (Q + N) + S · shardQ) / 2 ^ 128 + 3 (c (Q + N) + S · shardQ) ^ 2 / 2 ^ 257
  + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`,
  `N = pinnedBatchQueries q S`, `c = S + 11`.
* `verifyBytesPinned_soundness_v6_569_noFixed_plain_field`: the same bound, for a key whose
  constraints pass `Admissible.constraintsPlainOk`, on the event that the decoded preamble does
  not satisfy `BatchStatementHoldsFieldPlain` for the empty fixed traces.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  Polynomial

/-- **Outside the joint violation event, the statement with balance in the field holds**, for a
system without preprocessed indices: a witness of the Johnson balls whose tuples satisfy the
constraints and whose lookup messages are balanced in the field gives the tuples of
`BatchStatementHoldsField` for the empty fixed traces, whose fixed conjunct is vacuous; the
sender bound follows from the constraints, the size bounds of the preamble and the row budgets. -/
theorem batchStatementHoldsField_of_not_violates {B : BatchBounds}
    {sys : System Goldilocks Digest}
    (hnf : sys.preprocessedIndices.all Option.isNone = true) {pb : PinnedBatch}
    (hpre : PreOk sys B.toBounds pb.batch.preamble)
    (hrows : RowBudgetOk sys B.toBounds pb.batch.preamble)
    {s₀ : Digest} {θ : ℝ} {fslots slots width : ℕ}
    {l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)}
    {f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x}
    (h : ¬ BatchViolatesPinnedJ s₀ starkModel sys θ l f pb) :
    BatchStatementHoldsField starkModel sys (emptyTrace sys) B pb.batch.preamble := by
  refine Classical.byContradiction fun hnot => h fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
  refine ⟨w, fun q hq i => ?_, fun q _ hfix => ?_,
    ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩,
    senderBound_of_not_circCFail hpre hrows (fun q hq => (hpairs q hq).2), hbal⟩
  · exact natDegree_le_iff_degree_le.mpr
      (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i))
  · rw [preprocessedIndices_getD_eq_none hnf] at hfix
    exact absurd hfix (by simp)

/-- `verifyBytesPinned_soundness_v6_569_noFixed_field`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_fieldWith
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k : Key}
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
    ∃ verifyM, ComputesByteVerifier
    (fun G pb => P.pinnedBatchCheckOfWith qlog k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨verifyM, hv, hbound⟩ := VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_sqWith (qlog := qlog)
    (P := P) hdec hks hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  refine (prob_mono_of_outcome fun out l _ hE => ?_).trans
    ((hbound A (adv (encodeKey k)) Q (hadv _) output).trans (le_of_eq (add_assoc _ _ _).symm))
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun l' f hex => hbad ?_⟩
  obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, hcov, hchk, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
  rw [hbo] at hex ⊢
  exact batchStatementHoldsField_of_not_violates hnf (preOk_of_pinnedBatchCheckOfWith (qlog := qlog) hchk hcov)
    hcov.rows fun hv => hv hex

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys without fixed traces, with
lookup balance in the field**, for binary profiles at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)` with at most 64 bits of commit-phase proof
of work.

The key `k` fits the wire format, passes the checks of a key, and describes a pinned system
`sys` without preprocessed indices, passing the checks of an admissible key. Neither the integer
balance check of the key nor the statement checks of the profile are assumed. For every
byte-level adversary that makes at most `Q` queries on the bytes of every key, outputting claims,
messages and a proof: in the experiment that runs the adversary on the bytes of `k` and then the
byte-level check, the probability that `verifyBytesPinnedOf` accepts `k` with the adversary's
output, against an oracle agreeing with the final log, while the decoded preamble does not
satisfy `BatchStatementHoldsField` for the empty fixed traces, is at most
`(5 (Q + N) + S · shardQ) / 2 ^ 128 + 3 (c (Q + N) + S · shardQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`,
`N = pinnedBatchQueries q S`, `c = S + 11`.

The key condition: none beyond the checks above; the key commits to no fixed trace, and the
adversary receives the bytes of `k` itself. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_field {P : Profile} {k : Key}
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
              ¬ BatchStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_soundness_v6_569_noFixed_fieldWith (qlog := Stark.quotientLog) (hw := hw)
    (hck := hck) (hks := hks) (hnf := hnf) (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow)
    (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk) (s₀ := s₀) ..

/-- `verifyBytesPinned_soundness_v6_569_noFixed_plain_field`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_plain_fieldWith
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k : Key}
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
    ∃ verifyM, ComputesByteVerifier
    (fun G pb => P.pinnedBatchCheckOfWith qlog k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytesPinned_soundness_v6_569_noFixed_fieldWith (qlog := qlog) hw hck hks
    hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := fixedTraceOk_emptyTrace_of_key hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
  rw [hbo] at hS ⊢
  exact BatchStatementHoldsField.plain hS hplainC hT (heights_of_pinnedBatchCheckOfWith (qlog := qlog) hchk)

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys without fixed traces, with
every constraint enforced on every row and lookup balance in the field**, for a key whose
constraints pass `Admissible.constraintsPlainOk`: the event is that an accepted batch fails
`BatchStatementHoldsFieldPlain` for the empty fixed traces, whose zeros vanish on every row of
the main columns, for no particular lookup challenges.

The bound, with `N = pinnedBatchQueries q S`, `SQ = S · shardQueriesPinnedSponge` and
`c = S + 11`: `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`.

The key condition: none beyond the checks above; the key commits to no fixed trace, and the
adversary receives the bytes of `k` itself. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_plain_field {P : Profile} {k : Key}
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
              ¬ BatchStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_soundness_v6_569_noFixed_plain_fieldWith (qlog := Stark.quotientLog) (hw := hw)
    (hck := hck) (hks := hks) (hnf := hnf) (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow)
    (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk) (hplainC := hplainC)
    (s₀ := s₀) ..

end Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed
