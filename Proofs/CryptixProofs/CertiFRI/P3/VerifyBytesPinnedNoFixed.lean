import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedChecked
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedSoundSq

/-!
# Pinned byte-level soundness for keys without fixed traces

`verifyBytesPinned_soundness_v6_569_keyed_checked` (`P3/VerifyBytesPinnedKeyedChecked.lean`)
covers the keys `keyWith k₀ d`, whose commitment is a single root: by the trailer check of a key
(`Key.trailerOk`) such a key has at least one circuit with a fixed trace. This file covers the
other pinned keys, those with no fixed trace: no commitment (`preprocessedCommit = none`) and no
preprocessed index. Every pinned key that passes `Key.check` and describes a pinned system is of
one of the two kinds.

## Why a fixed key is enough here

A key with a commitment `d` to fixed traces, fixed in advance, is a constant of the experiment:
in the random-oracle model no oracle answer opens `d` except with negligible probability, so the
rows the verifier reads under `d` are tied to no fixed trace, and a soundness theorem for such a
key constrains its fixed columns by nothing. This is why the keyed theorem generates the key
inside the experiment. A key without fixed traces commits to nothing: the verifier opens no fixed
column, the statement has no fixed conjunct, and the fixed-key theorem
`verifyBytesPinned_soundness_v6_569_sq` (`P3/VerifyBytesPinnedSoundSq.lean`), with the key's
bytes handed to the adversary, says all there is to say.

## Main results

* `emptyTrace sys`: one empty fixed trace per circuit; `fixedTraceOk_emptyTrace_of_key`: it passes
  the shape check of fixed traces for a key without preprocessed indices.
* `batchStatementHolds_of_not_violates`: outside the joint violation event of the pinned batch
  verifier, a preamble within the bounds and the row budgets, with claims and messages passing
  `statementOk`, satisfies `BatchStatementHolds` for `emptyTrace sys`, when the system has no
  preprocessed index.
* `verifyBytesPinned_soundness_v6_569_noFixed`: **the bound**. The event is acceptance by
  `Profile.verifyBytesPinnedOf` of the key's bytes with the adversary's output, against an
  oracle agreeing with the final log, while the decoded preamble does not satisfy
  `BatchStatementHolds starkModel sys (emptyTrace sys) P.bounds`, the statement of the keyed
  theorem at `T = emptyTrace sys`. Its probability is at most
  `(5 (Q + N) + S · shardQ) / 2 ^ 128 + 3 (c (Q + N) + S · shardQ) ^ 2 / 2 ^ 257
  + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`, the bound of
  the keyed theorem with `fixedRootQueries = 0`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  Polynomial

/-! ## Systems without fixed traces -/

/-- The fixed traces of a system without fixed traces: one empty trace per circuit. -/
def emptyTrace (sys : System Goldilocks Digest) : FixedTrace Goldilocks :=
  Array.replicate sys.circuits.size #[]

theorem preprocessedIndices_getD_eq_none {sys : System Goldilocks Digest}
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (ci : ℕ) :
    sys.preprocessedIndices.getD ci none = none := by
  rw [Array.getD_eq_getD_getElem?]
  cases h : sys.preprocessedIndices[ci]? with
  | none => rfl
  | some o =>
    have hm := Array.mem_of_getElem? h
    have ho := (Array.all_eq_true_iff_forall_mem.mp hnf) o hm
    simpa only [Option.getD_some] using Option.isNone_iff_eq_none.mp ho

theorem fixedRows_emptyTrace (sys : System Goldilocks Digest) (ci : ℕ) :
    fixedRows (emptyTrace sys) ci = #[] := by
  unfold fixedRows emptyTrace
  rw [Array.getD_eq_getD_getElem?]
  by_cases h : ci < sys.circuits.size
  · simp [h]
  · simp [h]

/-- The empty fixed traces pass the shape check of a system without preprocessed indices. -/
theorem fixedTraceOk_emptyTrace {sys : System Goldilocks Digest}
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hsize : sys.preprocessedIndices.size ≤ sys.circuits.size) :
    fixedTraceOk sys (emptyTrace sys) = true := by
  simp only [fixedTraceOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨by simp [emptyTrace], hsize⟩, fun ci _ => ?_⟩
  rw [preprocessedIndices_getD_eq_none hnf ci, fixedRows_emptyTrace]
  rfl

/-- The pinned system of a key has the preprocessed indices of the key and one circuit per
circuit record. -/
theorem toPinnedSystem_indices {k : Key} {sys : System Goldilocks Digest}
    (hks : k.toPinnedSystem = some sys) :
    sys.preprocessedIndices = k.preprocessedIndices ∧ sys.circuits.size = k.circuits.size := by
  unfold Key.toPinnedSystem Key.buildSystem at hks
  split_ifs at hks
  obtain ⟨commit, -, rfl⟩ := Option.map_eq_some_iff.mp hks
  exact ⟨rfl, Array.size_map ..⟩

/-- **The empty fixed traces pass the shape check** for the pinned system of a key that fits the
wire format and has no preprocessed index: the hypothesis `fixedTraceOk sys T` of the keyed
theorem holds at `T = emptyTrace sys`. -/
theorem fixedTraceOk_emptyTrace_of_key {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) :
    fixedTraceOk sys (emptyTrace sys) = true := by
  obtain ⟨hi, hc⟩ := toPinnedSystem_indices hks
  refine fixedTraceOk_emptyTrace hnf ?_
  rw [hi, hc, (Key.wireOk_spec hw).indices_size]

/-! ## The statement outside the violation event -/

/-- `preOk_of_pinnedBatchCheckOf`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem preOk_of_pinnedBatchCheckOfWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {pb : PinnedBatch}
    (hchk : P.pinnedBatchCheckOfWith qlog key sys G pb = true)
    (hcov : BatchCoveredPinned sys P.bounds.toBounds pb) :
    PreOk sys P.bounds.toBounds pb.batch.preamble := by
  simp only [Profile.pinnedBatchCheckOfWith, Bool.and_eq_true] at hchk
  have hacc' := hchk.2
  simp only
    [verifyBatchPinnedOfWith, Stark.verifyBatchPinnedWith, Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨-, hszb⟩, -⟩, ⟨-, hall⟩, -⟩ := hacc'
  have hsz : pb.batch.preamble.headers.size = pb.batch.proofs.size := beq_iff_eq.mp hszb
  refine ⟨hcov.covered.shards, fun hdr hh => ?_, hcov.covered.messages,
    hcov.covered.message_len⟩
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hh
  have hlt : i < pb.batch.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hi).1
  have hs := hall ((hdr, pb.batch.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hi, Array.getElem?_eq_getElem hlt⟩)
  simp only [shardOkPinnedWith, Bool.and_eq_true, beq_iff_eq] at hs
  exact headerOk_of_shardOkSWith (qlog := qlog) sys _ hs.1.1.1.1 hs.1.1.1.2 hs.1.2 (hcov.covered.claims hdr hh).1
    (hcov.covered.claims hdr hh).2

/-- A batch accepted by the byte-level check of a pinned profile, within the bounds and the row
budgets, has a preamble within the size bounds: every header agrees with a proof that passes the
shape check. -/
theorem preOk_of_pinnedBatchCheckOf {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {pb : PinnedBatch}
    (hchk : P.pinnedBatchCheckOf key sys G pb = true)
    (hcov : BatchCoveredPinned sys P.bounds.toBounds pb) :
    PreOk sys P.bounds.toBounds pb.batch.preamble :=
  preOk_of_pinnedBatchCheckOfWith (qlog := Stark.quotientLog) (hchk := hchk) (hcov := hcov) ..

/-- **Outside the joint violation event, the statement holds**, for a system without
preprocessed indices: a witness of the Johnson balls whose tuples satisfy the constraints and
whose lookup messages are balanced in the field gives, under the checks of the key and of the
statement, the tuples of `BatchStatementHolds` for the empty fixed traces, whose fixed conjunct
is vacuous. -/
theorem batchStatementHolds_of_not_violates {B : BatchBounds} {sys : System Goldilocks Digest}
    (hnf : sys.preprocessedIndices.all Option.isNone = true) {pb : PinnedBatch}
    (hpre : PreOk sys B.toBounds pb.batch.preamble)
    (hrows : RowBudgetOk sys B.toBounds pb.batch.preamble)
    (hkey : balanceKeyOk Goldilocks.order B sys = true)
    (hst : Model.statementOk sys (Model.preambleClaims pb.batch.preamble)
      pb.batch.preamble.messages = true)
    {s₀ : Digest} {θ : ℝ} {fslots slots width : ℕ}
    {l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)}
    {f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x}
    (h : ¬ BatchViolatesPinnedJ s₀ starkModel sys θ l f pb) :
    BatchStatementHolds starkModel sys (emptyTrace sys) B pb.batch.preamble := by
  have := fp3Model_charP
  refine Classical.byContradiction fun hnot => h fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
  obtain ⟨S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩ :=
    intBalanced_batchItemsJ_of_checks hpre hrows (fun q hq => (hpairs q hq).2) hbal hkey hst
  refine ⟨w, fun q hq i => ?_, fun q _ hfix => ?_,
    ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩, S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩
  · exact natDegree_le_iff_degree_le.mpr
      (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i))
  · rw [preprocessedIndices_getD_eq_none hnf] at hfix
    exact absurd hfix (by simp)

/-! ## Soundness -/

/-- `verifyBytesPinned_soundness_v6_569_noFixed`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_soundness_v6_569_noFixedWith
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
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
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
              ¬ BatchStatementHolds starkModel sys (emptyTrace sys) P.bounds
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
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, -, -, hb, hcov, hchk, hcl, hml,
    hadmit⟩ := Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
  rw [hbo] at hex ⊢
  have hst := Profile.statementAdmitted_spec hadmit hstmt
  rw [← hcl, ← hml, VerifyBytesPinnedKeyed.batchClaims_eq] at hst
  exact batchStatementHolds_of_not_violates hnf
    (preOk_of_pinnedBatchCheckOfWith (qlog := qlog) hchk hcov) hcov.rows
    hkey hst fun hv => hv hex

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys without fixed traces**, for
binary profiles at `(logBlowup 2, ≥ 128 queries, query proof of work 20)` with at most 64 bits of
commit-phase proof of work and the statement checks on.

The key `k` fits the wire format, passes the checks of a key, and describes a pinned system
`sys` without preprocessed indices, passing the checks of an admissible key and the integer
balance check. For every byte-level adversary that makes at most `Q` queries on the bytes of
every key, outputting claims, messages and a proof: in the experiment that runs the adversary on
the bytes of `k` and then the byte-level check, the probability that `verifyBytesPinnedOf`
accepts `k` with the adversary's output, against an oracle agreeing with the final log, while the
decoded preamble does not satisfy `BatchStatementHolds` for the empty fixed traces, is at most
`(5 (Q + N) + S · shardQ) / 2 ^ 128 + 3 (c (Q + N) + S · shardQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`,
`N = pinnedBatchQueries q S`, `c = S + 11`.

The statement is that of `verifyBytesPinned_soundness_v6_569_keyed_checked` at
`T = emptyTrace sys`, which passes `fixedTraceOk` (`fixedTraceOk_emptyTrace_of_key`), with the
key `k` in place of `keyWith k₀ d` and no key generation (`fixedRootQueries = 0`). By the trailer
check, a key that passes `Key.check` and describes a pinned system either has a commitment of one
root and a circuit with a fixed trace, and is `keyWith k₀ d` for `k₀ = k`, or has no commitment
and no preprocessed index, and is covered here.

The key condition: none beyond the checks above; the key commits to no fixed trace, and the
adversary receives the bytes of `k` itself. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed {P : Profile} {k : Key}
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
              ¬ BatchStatementHolds starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_soundness_v6_569_noFixedWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck)
    (hks := hks) (hnf := hnf) (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow)
    (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk) (hkey := hkey)
    (hstmt := hstmt) (s₀ := s₀) ..

end Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed
