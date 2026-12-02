import CertiFriProofs.P3.VerifyBytesPinnedKeyedChecked
import CertiFriProofs.Exec.Stark.StatementPlain

/-!
# Pinned byte-level soundness for generated keys, with constraints enforced on every row

`verifyBytesPinned_soundness_v6_569_keyed_plain`: the bound of
`verifyBytesPinned_soundness_v6_569_keyed_checked`, for a key whose constraints read neither the
lookup trace nor a public value (the executable check `Admissible.constraintsPlainOk`), on the
event that an accepted batch fails `BatchStatementHoldsPlain`: every constraint of every active
circuit vanishes on every row of the fixed and main columns, for no particular lookup challenges.
-/

namespace CertiFri.P3.VerifyBytesPinnedKeyed

open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark CertiFri.Stark
open CertiFri.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned CertiFri.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed

/-- **Random-oracle soundness of the pinned byte-level verifier for keys generated from fixed
traces, with every constraint enforced on every row**, for a template key whose wire widths pass
`Key.wireOk` and whose constraints pass `Admissible.constraintsPlainOk`. -/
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
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (BatchStatementHolds.plain hS hplainC)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

end CertiFri.P3.VerifyBytesPinnedKeyed
