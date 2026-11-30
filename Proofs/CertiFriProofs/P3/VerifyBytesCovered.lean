import CertiFriP3.VerifyBytes
import CertiFriProofs.Exec.Stark.AdmissibleSound

/-!
# Acceptance by the byte-level verifier implies coverage

The soundness theorems for pruned batch proofs bound the probability of an
event of the form `accepts ∧ BatchCoveredPruned B a ∧ bad`. The byte-level
verifier of a profile (`Profile.verifyBytes`) checks the bounds before it runs
the STARK verifier, so the coverage conjunct holds for every batch it accepts:
`Profile.verifyBytes_covered`.
-/

namespace CertiFri.Stark

open CertiFri.Exec.Stark CertiFri.P3 CertiFri.P3.Wire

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
  obtain ⟨hzk, key, sys, expected, b, hk, hs, hf, hc, hb, hpre, hv, hcl⟩ :=
    Profile.verifyBytes_eq_true h
  exact ⟨hzk, key, sys, expected, b, hk, hs, hf, hc, hb,
    Admissible.batchCoveredOk_sound (Profile.preambleOk_spec hpre).1, hv, hcl⟩

end CertiFri.Stark
