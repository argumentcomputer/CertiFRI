import CertiFriP3.VerifyBytes
import CertiFriProofs.Exec.Stark.PrunedTensor

/-!
# Acceptance by the byte-level verifier implies coverage

The soundness theorems for pruned batch proofs bound the probability of an
event of the form `accepts ∧ BatchCoveredPruned B a ∧ bad`. The byte-level
verifier of a profile (`Profile.verifyBytes`) checks the bounds before it runs
the STARK verifier, so the coverage conjunct holds for every batch it accepts:
`Profile.verifyBytes_covered`.
-/

namespace CertiFri.P3

open CertiFri.Stark CertiFri.Exec.Stark CertiFri.P3.Wire

/-- The bounds of the proofs package with the sizes of a `BatchBounds`. -/
def BatchBounds.toBounds (B : BatchBounds) : Bounds :=
  ⟨B.shards, B.claims, B.messages, B.len⟩

theorem batchCoveredOk_covered {B : BatchBounds} {b : Batch} (h : batchCoveredOk B b = true) :
    BatchCoveredPruned B.toBounds b := by
  obtain ⟨hs, hh, hm, hl⟩ := batchCoveredOk_sound h
  exact ⟨hs, hh, hm, hl⟩

/-- **Acceptance by the byte-level verifier.** If `P.verifyBytes` accepts, the
profile is not hiding, the key, the expected claims and the batch decode, the
key describes a system with the profile's FRI parameters, the batch is within
the profile's bounds (`BatchCoveredPruned`), the profile's STARK verifier
accepts it from the key's initial challenger state, and it carries exactly
the expected claims. -/
theorem Profile.verifyBytes_covered {P : Profile} {vkBytes claimsBytes proofBytes : ByteArray}
    (h : P.verifyBytes vkBytes claimsBytes proofBytes = true) :
    P.zk = false ∧ ∃ key sys expected b,
      decodeKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeBatch proofBytes = some b
        ∧ BatchCoveredPruned P.bounds.toBounds b
        ∧ P.verifyBatch (v6BatchInit key) sys b = true
        ∧ batchClaims b = expected := by
  obtain ⟨hzk, key, sys, expected, b, hk, hs, hf, hc, hb, hcov, hv, hcl⟩ :=
    Profile.verifyBytes_eq_true h
  exact ⟨hzk, key, sys, expected, b, hk, hs, hf, hc, hb, batchCoveredOk_covered hcov, hv, hcl⟩

end CertiFri.P3
