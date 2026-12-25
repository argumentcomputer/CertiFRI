import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedChecked
import CryptixProofs.CertiFRI.Exec.Stark.StatementPlain

/-!
# Pinned byte-level soundness for generated keys, with constraints enforced on every row

`verifyBytesPinned_soundness_v6_569_keyed_plain`: the bound of
`verifyBytesPinned_soundness_v6_569_keyed_checked`, for a key whose constraints read neither the
lookup trace nor a public value (the executable check `Admissible.constraintsPlainOk`), on the
event that an accepted batch fails `BatchStatementHoldsPlain`: the fixed coordinates are the
fixed traces on every row, and every constraint of every active circuit vanishes on every row of
the fixed and main columns, for no particular lookup challenges.

`heights_of_verifyBytesPinnedOf`: the byte-level verifier accepts only batches whose active
circuits with a fixed trace have the height of that fixed trace.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed

/-- `heights_of_verifyBytesPinnedOf`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem heights_of_verifyBytesPinnedOfWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    ∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  obtain ⟨-, -, key, sys', expected, msgs, pb, hk, hs, -, -, -, hb, -, hchk, -, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
  rw [hdec] at hk
  cases hk
  rw [hsys] at hs
  cases hs
  have hbo : pinnedBatchOf proofBytes = pb := by simp [pinnedBatchOf, hb]
  rw [hbo]
  simp only [Profile.pinnedBatchCheckOfWith, Bool.and_eq_true] at hchk
  exact heights_of_verifyBatchPinnedWith (qlog := qlog) (sys := sys.withFixedCommit d) hchk.2

/-- **An accepted batch for a generated key has the heights of the fixed traces**: every active
circuit with a fixed trace of every header of the decoded preamble has trace height
`preprocessedHeight`, read off the shape check of the pinned verifier. -/
theorem heights_of_verifyBytesPinnedOf {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    ∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
  heights_of_verifyBytesPinnedOfWith (qlog := Stark.quotientLog) (hdec := hdec) (hsys := hsys)
    (hacc := hacc)

/-- **Random-oracle soundness of the pinned byte-level verifier for keys generated from fixed
traces, with every constraint enforced on every row**, for a template key whose wire widths pass
`Key.wireOk` and whose constraints pass `Admissible.constraintsPlainOk`.

The bound, with `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`,
`M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQueriesPinnedSponge` and `c = S + 11`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.

The key condition: the key is generated inside the experiment from `T`, and the theorem applies
to an imported key `k` exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`, which a
consumer establishes by running `FixedKeygen.fixedRoot sys T` and comparing it with the
commitment of the key (`FixedKeygenEq.fixedRoot_eq`,
`FixedKeygenEq.keyedExperiment_root_eq_fixedRoot`,
`VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base`). -/
theorem verifyBytesPinned_soundness_v6_569_keyed_plain {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ BatchStatementHoldsPlain starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytesPinned_soundness_v6_569_keyed_checked hw hck
    hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      BatchStatementHolds.plain hS hplainC hT (heights_of_verifyBytesPinnedOf hdec hsys hG.2))⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed
