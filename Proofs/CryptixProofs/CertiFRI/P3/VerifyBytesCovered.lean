import Cryptix.CertiFRI.P3.VerifyBytes
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound

/-!
# Acceptance by the byte-level verifier implies coverage

The soundness theorems for pruned batch proofs bound the probability of an
event of the form `accepts ∧ BatchCoveredPruned B a ∧ bad`. The byte-level
verifier of a profile (`Profile.verifyBytes`) checks the bounds before it runs
the STARK verifier, so the coverage conjunct holds for every batch it accepts:
`Profile.verifyBytes_covered`.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- **Acceptance by the byte-level verifier.** If `P.verifyBytes` accepts, the
profile is not hiding, the key, the expected claims, the expected messages and the batch
decode, the key describes a system with the profile's FRI parameters, the batch is within the
profile's bounds (`BatchCoveredPruned`), the profile's STARK verifier accepts it from the key's
initial challenger state, and it carries exactly the expected claims and messages. -/
theorem Profile.verifyBytes_covered {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.zk = false ∧ ∃ key sys expected msgs b,
      decodeKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs
        ∧ decodeBatch proofBytes = some b
        ∧ BatchCoveredPruned P.bounds.toBounds b
        ∧ P.verifyBatch (v6BatchInit key) sys b = true
        ∧ batchClaims b = expected ∧ b.preamble.messages = msgs
        ∧ P.statementAdmitted sys expected msgs = true := by
  obtain ⟨hzk, key, sys, expected, msgs, b, hk, hs, hf, hc, hm, hb, hpre, hv, hcl, hms, hadm⟩ :=
    Profile.verifyBytes_eq_true h
  exact ⟨hzk, key, sys, expected, msgs, b, hk, hs, hf, hc, hm, hb,
    Admissible.batchCoveredOk_sound (Profile.preambleOk_spec hpre).1, hv, hcl, hms, hadm⟩

end Cryptix.CertiFRI.Stark
